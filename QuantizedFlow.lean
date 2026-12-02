import Mathlib

namespace NiceDomination
open Finset
variable {E V W : Type*} [Fintype E] [Fintype V] [Fintype W]
variable [DecidableEq E] [DecidableEq V] [DecidableEq W]

/-- Sum the coordinates of f incident with each target vertex. -/
def push (p : E → V) (f : E → ℤ) (v : V) := ∑ i, if p i = v then f i else 0

def star (p : E → V) (r : V → E) (f : E → ℤ) (e : E) :=
  f e - push r (push p f) e

def anchor (r : V → E) := push r (fun _ => (1 : ℤ))

def lower (r s t : V → E) (e : E) :=
  -15 * anchor r e + 20 * anchor s e - 6 * anchor t e

def flow (a b c : E → V) (r s t : V → E) (f g h : E → ℤ) (e : E) :=
  15 * star a r f e + 10 * star b s g e + 6 * star c t h e

theorem push_comp (p : E → V) (q : V → W) (f : E → ℤ) :
    push q (push p f) = push (q ∘ p) f := by
  funext w
  have exchange (v : V) : (if q v = w then push p f v else 0) =
      ∑ e, if p e = v then (if q (p e) = w then f e else 0) else 0 := by
    by_cases h : q v = w
    · rw [if_pos h]
      exact Finset.sum_congr rfl fun i _ => by by_cases hp : p i = v <;> simp [hp,h]
    · rw [if_neg h]
      symm
      exact Finset.sum_eq_zero fun i _ => by by_cases hp : p i = v <;> simp [hp,h]
  change (∑ v, if q v = w then push p f v else 0) = _
  simp_rw [exchange]
  rw [Finset.sum_comm]
  simp [push]

theorem push_id (f : V → ℤ) : push id f = f := by ext; simp [push]

theorem push_section {p : E → V} {r : V → E} (hr : Function.RightInverse r p)
    (f : V → ℤ) : push p (push r f) = f := by
  rw [push_comp,show p ∘ r = id from funext hr, push_id]

theorem push_sub (p : E → V) (f g : E → ℤ) :
    push p (fun e => f e - g e) = fun v => push p f v - push p g v := by
  funext v
  unfold push
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

theorem push_linear (p : E → V) (A B C : ℤ) (f g h : E → ℤ) (v : V) :
    push p (fun e => A*f e + B*g e + C*h e) v =
    A*push p f v + B*push p g v + C*push p h v := by
  unfold push
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split <;> simp_all

theorem push_star {p : E → V} {r : V → E} (hr : Function.RightInverse r p)
    (f : E → ℤ) (v : V) : push p (star p r f) v = 0 := by
  unfold star
  rw [push_sub,push_section hr]
  simp

theorem push_anchor {p : E → V} {r : V → E} (hr : Function.RightInverse r p)
    (v : V) : push p (anchor r) v = 1 := congrFun (push_section hr _) v

theorem mass (p : E → V) (f : E → ℤ) : ∑ v, push p f v = ∑ e, f e := by
  unfold push
  rw [Finset.sum_comm]
  simp

theorem star_mass (p : E → V) (r : V → E) (f : E → ℤ) : ∑ e, star p r f e = 0 := by
  simp [star,Finset.sum_sub_distrib,mass]

theorem anchor_mass (r : V → E) : ∑ e, anchor r e = Fintype.card V := by
  simp [anchor,mass]

theorem push_nonneg (p : E → V) {f : E → ℤ} (hf : ∀ e, 0 ≤ f e) (v : V) :
    0 ≤ push p f v := Finset.sum_nonneg fun i _ => by split <;> simp [hf]

theorem unit_margins {f : V → ℤ} (h : ∀ v, 1 ≤ f v)
    (mass_eq : ∑ v, f v = Fintype.card V) : ∀ v, f v = 1 := by
  intro v
  have hz : ∑ v, (f v - 1) = 0 := by simp [Finset.sum_sub_distrib,mass_eq]
  have he := Finset.single_le_sum (f:=fun v => f v - 1) (fun i _ => by linarith [h i]) (mem_univ v)
  linarith [h v]

def Perfect (a b c : E → V) : Prop :=
  ∃ z : E → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧
    (∀ v, push a z v = 1) ∧ (∀ v, push b z v = 1) ∧ (∀ v, push c z v = 1)

/-- Each feasible slack vector is itself a matching indicator, and every matching indicator occurs. -/
theorem matching_indicator_iff_slack (a b c : E → V) (r s t : V → E)
    (hr : Function.RightInverse r a) (hs : Function.RightInverse s b) (ht : Function.RightInverse t c)
    (z₀ : E → ℤ) :
    ((∀ e, z₀ e = 0 ∨ z₀ e = 1) ∧ (∀ v, push a z₀ v = 1) ∧
     (∀ v, push b z₀ v = 1) ∧ (∀ v, push c z₀ v = 1)) ↔
    (∀ e, 0 ≤ z₀ e) ∧ ∃ f g h : E → ℤ,
      ∀ e, flow a b c r s t f g h e = lower r s t e + z₀ e := by
  constructor
  · rintro ⟨hz,ha,hb,hc⟩
    refine ⟨(fun i => by rcases hz i with h | h <;> omega), z₀, fun i => -2*z₀ i, z₀, fun i => ?_⟩
    have hb' : push b (fun i => -2*z₀ i) = fun _ => -2 := by
      funext v
      change push b (fun i => -2*z₀ i) v = -2
      have hh := push_linear b (-2) 0 0 z₀ z₀ z₀ v
      simpa [hb] using hh
    have zB : push s (fun _ => (-2:ℤ)) i = -2 * anchor s i := by
      have hh := push_linear s (-2) 0 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) i
      simpa [anchor] using hh
    unfold flow lower star
    rw [show push a z₀ = fun _ => 1 from funext ha, hb',show push c z₀ = fun _ => 1 from funext hc,zB]
    unfold anchor
    rcases hz i with hi | hi <;> rw [hi] <;> linarith
  · rintro ⟨nonneg,f,g,h,realize⟩
    let X := lower r s t
    let Y := flow a b c r s t f g h
    let z := fun e => Y e - X e
    have hz (e : E) : z e = z₀ e := by
      dsimp [z, Y, X]
      rw [realize e]
      ring
    have pos (e : E) : 0 ≤ z e := (hz e).symm ▸ nonneg e
    rw [← funext hz]
    have total : ∑ e, z e = Fintype.card V := by
      unfold z Y X flow lower
      simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,star_mass,anchor_mass]
      ring
    have allmass (p : E → V) : ∑ v, push p z v = Fintype.card V := (mass p z).trans total
    have marginal (p : E → V) (v : V) : push p z v =
        15*push p (star a r f) v + 10*push p (star b s g) v + 6*push p (star c t h) v -
        ((-15)*push p (anchor r) v + 20*push p (anchor s) v + (-6)*push p (anchor t) v) := by
      unfold z Y X flow lower
      rw [push_sub]
      simp only [sub_eq_add_neg,← neg_mul]
      rw [push_linear,push_linear]
    have a1 (v : V) : push a z v = 1 := by
      apply unit_margins (f:=push a z) _ (allmass a) v
      intro k
      have m := marginal a k
      rw [push_star hr,push_anchor hr] at m
      have n := push_nonneg a pos k
      omega
    have b1 (v : V) : push b z v = 1 := by
      apply unit_margins (f:=push b z) _ (allmass b) v
      intro k
      have m := marginal b k
      rw [push_star hs,push_anchor hs] at m
      have n := push_nonneg b pos k
      omega
    have c1 (v : V) : push c z v = 1 := by
      apply unit_margins (f:=push c z) _ (allmass c) v
      intro k
      have m := marginal c k
      rw [push_star ht,push_anchor ht] at m
      have n := push_nonneg c pos k
      omega
    refine ⟨?_,a1,b1,c1⟩
    intro e
    have v := a1 (a e)
    have bound := Finset.single_le_sum (f:=fun i => if a i = a e then z i else 0)
      (fun i _ => by split <;> simp [pos]) (Finset.mem_univ e)
    change (if a e = a e then z e else 0) ≤ push a z (a e) at bound
    simp [v] at bound
    have := pos e
    omega

theorem reduction (a b c : E → V) (r s t : V → E)
    (hr : Function.RightInverse r a) (hs : Function.RightInverse s b) (ht : Function.RightInverse t c) :
    Perfect a b c ↔ ∃ f g h : E → ℤ, ∀ e, lower r s t e ≤ flow a b c r s t f g h e := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hn,f,g,h,he⟩ := (matching_indicator_iff_slack a b c r s t hr hs ht z).mp hz
    exact ⟨f, g, h, fun e => by rw [he e]; linarith [hn e]⟩
  · rintro ⟨f,g,h,feas⟩
    let z := fun e => flow a b c r s t f g h e - lower r s t e
    refine ⟨z, (matching_indicator_iff_slack a b c r s t hr hs ht z).mpr ?_⟩
    exact ⟨fun e => sub_nonneg.mpr (feas e), f, g, h, fun e => by dsimp [z]; ring⟩

/-- A column with multiplier k on the arc joining i to j. A self-loop is a
zero column and may be discarded. -/
def column (k : ℤ) (i j e : E) : ℤ :=
  k*((if i=e then 1 else 0) - (if j=e then 1 else 0))

/-- One integer coefficient for each of the three columns supplied per triple. -/
def combination (a b c : E → V) (r s t : V → E) (f g h : E → ℤ) (e : E) :=
  ∑ i, (f i * column 15 i (r (a i)) e + g i * column 10 i (s (b i)) e +
        h i * column 6 i (t (c i)) e)

theorem single_star (k : ℤ) (p : E → V) (r : V → E) (f : E → ℤ) (e : E) :
    (∑ i, f i * column k i (r (p i)) e) = k * star p r f e := by
  unfold star
  rw [push_comp]
  unfold push
  rw [mul_sub, Finset.mul_sum]
  have one (i : E) : f i * column k i (r (p i)) e =
      k*(if i=e then f i else 0) - k*(if r (p i)=e then f i else 0) := by
    unfold column
    split_ifs <;> ring
  simp_rw [one, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum]
  simp

theorem as_columns (a b c : E → V) (r s t : V → E) (f g h : E → ℤ) (e : E) :
    combination a b c r s t f g h e = flow a b c r s t f g h e := by
  simp only [combination,flow, Finset.sum_add_distrib,single_star]

theorem anchor_zero_one {p : E → V} {r : V → E} (hr : Function.RightInverse r p) (e : E) :
    anchor r e = 0 ∨ anchor r e = 1 := by
  by_cases he : r (p e) = e
  · right
    have eqv (v : V) : r v = e ↔ v = p e := by
      constructor
      · intro h
        rw [← h,hr v]
      · rintro rfl
        exact he
    simp [anchor,push,eqv]
  · left
    apply Finset.sum_eq_zero
    intro v _
    have h : r v ≠ e := by
      intro h
      apply he
      rw [← h,hr v]
    simp [h]

theorem bounds (a b c : E → V) (r s t : V → E)
    (hr : Function.RightInverse r a) (hs : Function.RightInverse s b) (ht : Function.RightInverse t c)
    (e : E) : -21 ≤ lower r s t e ∧ lower r s t e ≤ 20 := by
  unfold lower
  rcases anchor_zero_one hr e with ha | ha <;>
    rcases anchor_zero_one hs e with hb | hb <;>
    rcases anchor_zero_one ht e with hc | hc <;> rw [ha,hb,hc] <;> norm_num



/-- The finite matching reduction, with the target expressed as an explicit integer column lattice. -/
theorem matching_iff_domination (a b c : E → V) (r s t : V → E)
    (hr : Function.RightInverse r a) (hs : Function.RightInverse s b)
    (ht : Function.RightInverse t c) :
    (∀ e, -21 ≤ lower r s t e ∧ lower r s t e ≤ 20) ∧
    (Perfect a b c ↔ ∃ f g h : E → ℤ,
      ∀ e, lower r s t e ≤ combination a b c r s t f g h e) := by
  refine ⟨bounds a b c r s t hr hs ht, ?_⟩
  simpa only [as_columns] using reduction a b c r s t hr hs ht


/-- Net inflow at an old vertex after subdividing every edge. The coefficients
a and b describe respectively the tail and head halves of each directed path. -/
def oldInflow (tail head : E → V) (w a b : E → ℤ) (v : V) : ℤ :=
  push head (fun e => w e * b e) v - push tail (fun e => w e * a e) v

/-- A fresh degree-two vertex has zero lower bound, so its surplus can be
returned to the old tail. Collapsing all paths preserves feasibility. -/
theorem subdivision_iff (tail head : E → V) (w : E → ℤ) (d : V → ℤ) :
    (∃ f : E → ℤ, ∀ v, d v ≤ oldInflow tail head w f f v) ↔
    (∃ a b : E → ℤ, (∀ e, 0 ≤ w e * a e - w e * b e) ∧
      ∀ v, d v ≤ oldInflow tail head w a b v) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, f, by simp, hf⟩
  · rintro ⟨a, b, middle, old⟩
    refine ⟨b, fun v => (old v).trans ?_⟩
    unfold oldInflow
    apply sub_le_sub_left
    unfold push
    apply Finset.sum_le_sum
    intro e _
    by_cases hv : tail e = v
    · simp only [hv, if_true]
      exact sub_nonneg.mp (middle e)
    · simp [hv]

end NiceDomination

#print axioms NiceDomination.matching_indicator_iff_slack
#print axioms NiceDomination.matching_iff_domination

#print axioms NiceDomination.subdivision_iff
