module

public import OAI.NumberTheory.EffectiveVojta.PolynomialEncoding
public import OAI.NumberTheory.Transcendence.Effective.StandardCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Computable arithmetic over ℚ[t]/(q) and multivariate polynomial codes

Purely `ℤ × ℕ` / `List` computable arithmetic on `RatCode`, `Coeff`
(reduced modulo a nonzero rational polynomial `q`), and `Poly`
(canonicalized multivariate polynomial codes over `Fin n`), together
with exact soundness theorems and `Primrec` / `Computable` witnesses.
-/

@[expose] public section

namespace JSP1049

open OAI.NumberTheory.EffectiveVojta

/-! ## Pure `ℤ × ℕ` rational code arithmetic -/

/-- Normalize a rational number code purely on `ℤ × ℕ`. -/
def normRat (r : RatCode) : RatCode :=
  if r.2 == 0 || r.1 == 0 then (0, 1)
  else
    let g := Nat.gcd r.1.natAbs r.2
    (r.1 / (g : ℤ), r.2 / g)

@[simp] theorem normRat_val (r : RatCode) : RatCode.val (normRat r) = RatCode.val r := by
  unfold normRat RatCode.val OAI.NumberTheory.Transcendence.Effective.decodeRat
  by_cases h0 : (r.2 == 0 || r.1 == 0) = true
  · rw [ite_eq_left h0]
    simp only [Bool.or_eq_true, beq_iff_eq] at h0
    rcases h0 with hb | ha
    · simp [hb]
    · simp [ha]
  · rw [ite_eq_right h0]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
    obtain ⟨hb, ha⟩ := h0
    set g := Nat.gcd r.1.natAbs r.2
    have hga : (g : ℤ) ∣ r.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hgb : g ∣ r.2 := Nat.gcd_dvd_right _ _
    have hg0 : (g : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_right r.1.natAbs (Nat.pos_of_ne_zero hb)).ne'
    have h1 : ((r.1 / (g : ℤ) : ℤ) : ℚ) = (r.1 : ℚ) / (g : ℚ) := by
      obtain ⟨k, hk⟩ := hga
      rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast (by exact_mod_cast hg0 : (g : ℤ) ≠ 0) : (g : ℤ) ≠ 0)]
      push_cast; field_simp
    have h2 : ((r.2 / g : ℕ) : ℚ) = (r.2 : ℚ) / (g : ℚ) := by
      obtain ⟨k, hk⟩ := hgb
      have hg_nat : g ≠ 0 := by intro h; apply hg0; simp [h]
      rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg_nat)]
      push_cast; field_simp
    push_cast at h1 h2 ⊢
    rw [h1, h2, div_div_div_cancel_right₀ hg0]

def ratAdd (a b : RatCode) : RatCode :=
  if a.2 == 0 then normRat b
  else if b.2 == 0 then normRat a
  else normRat (a.1 * (b.2 : ℤ) + b.1 * (a.2 : ℤ), a.2 * b.2)

def ratNeg (a : RatCode) : RatCode := normRat (-a.1, a.2)
def ratSub (a b : RatCode) : RatCode := ratAdd a (ratNeg b)
def ratMul (a b : RatCode) : RatCode := normRat (a.1 * b.1, a.2 * b.2)

def ratInv (a : RatCode) : RatCode :=
  if a.1 == 0 || a.2 == 0 then (0, 1)
  else if a.1 < 0 then normRat (-(a.2 : ℤ), a.1.natAbs)
  else normRat ((a.2 : ℤ), a.1.natAbs)

def ratIsZero (a : RatCode) : Bool := a.1 == 0 || a.2 == 0

theorem ratIsZero_iff (a : RatCode) : ratIsZero a = true ↔ RatCode.val a = 0 := by
  simp [ratIsZero, RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat,
    div_eq_zero_iff]

@[simp] theorem ratAdd_val (a b : RatCode) : RatCode.val (ratAdd a b) = RatCode.val a + RatCode.val b := by
  unfold ratAdd
  by_cases ha : (a.2 == 0) = true
  · rw [ite_eq_left ha, normRat_val]
    simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, beq_iff_eq.mp ha]
  · rw [ite_eq_right ha]
    by_cases hb : (b.2 == 0) = true
    · rw [ite_eq_left hb, normRat_val]
      simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, beq_iff_eq.mp hb]
    · rw [ite_eq_right hb, normRat_val]
      simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
      have ha' : (a.2 : ℚ) ≠ 0 := by exact_mod_cast (show a.2 ≠ 0 by simpa using ha)
      have hb' : (b.2 : ℚ) ≠ 0 := by exact_mod_cast (show b.2 ≠ 0 by simpa using hb)
      push_cast; field_simp

@[simp] theorem ratNeg_val (a : RatCode) : RatCode.val (ratNeg a) = -RatCode.val a := by
  unfold ratNeg
  rw [normRat_val]
  simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  push_cast; rw [neg_div]

@[simp] theorem ratSub_val (a b : RatCode) : RatCode.val (ratSub a b) = RatCode.val a - RatCode.val b := by
  simp [ratSub, sub_eq_add_neg]

@[simp] theorem ratMul_val (a b : RatCode) : RatCode.val (ratMul a b) = RatCode.val a * RatCode.val b := by
  unfold ratMul
  rw [normRat_val]
  simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  push_cast; ring

@[simp] theorem ratInv_val (a : RatCode) : RatCode.val (ratInv a) = (RatCode.val a)⁻¹ := by
  unfold ratInv
  by_cases hz : (a.1 == 0 || a.2 == 0) = true
  · rw [ite_eq_left hz]
    have h0 : RatCode.val a = 0 := (ratIsZero_iff a).mp hz
    rw [h0, inv_zero]
    simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  · rw [ite_eq_right hz]
    by_cases hneg : a.1 < 0
    · rw [ite_eq_left hneg, normRat_val]
      simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
      have habs : (a.1.natAbs : ℤ) = -a.1 := Int.ofNat_natAbs_of_nonpos hneg.le
      have habs_q : (a.1.natAbs : ℚ) = -(a.1 : ℚ) := by
        have := congrArg (fun x : ℤ => (x : ℚ)) habs; simpa using this
      push_cast; rw [habs_q, div_neg, neg_div, neg_neg, inv_div]
    · rw [ite_eq_right hneg, normRat_val]
      simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
      have habs : (a.1.natAbs : ℤ) = a.1 := Int.natAbs_of_nonneg (not_lt.mp hneg)
      have habs_q : (a.1.natAbs : ℚ) = (a.1 : ℚ) := by
        have := congrArg (fun x : ℤ => (x : ℚ)) habs; simpa using this
      push_cast; rw [habs_q, inv_div]

/-! ## Univariate rational polynomial arithmetic (`Coeff`) -/

def coeffTrimStep (r : RatCode) (ts : Coeff) : Coeff :=
  match ts with
  | [] => if ratIsZero r then [] else [normRat r]
  | _ :: _ => normRat r :: ts

/-- Trim trailing zero coefficients from a `Coeff` list. -/
def coeffTrim (p : Coeff) : Coeff :=
  p.foldr coeffTrimStep []

theorem coeffTrim_nil : coeffTrim [] = [] := rfl

theorem coeffTrim_cons (r : RatCode) (rs : Coeff) :
    coeffTrim (r :: rs) = coeffTrimStep r (coeffTrim rs) := rfl

theorem coeffTrim_val (p : Coeff) : Coeff.val (coeffTrim p) = Coeff.val p := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    rw [coeffTrim_cons, Coeff.val_cons]
    unfold coeffTrimStep
    cases h : coeffTrim rs with
    | nil =>
      rw [h] at ih
      simp only [Coeff.val_nil] at ih
      rw [← ih, mul_zero, add_zero]
      by_cases hz : ratIsZero r = true
      · simp [hz, (ratIsZero_iff r).mp hz, Coeff.val_nil]
      · simp [hz, Coeff.val_cons, Coeff.val_nil]
    | cons t ts =>
      rw [← ih, h, Coeff.val_cons, normRat_val]

theorem coeffTrim_eq_nil_iff (p : Coeff) : coeffTrim p = [] ↔ Coeff.val p = 0 := by
  constructor
  · intro h
    rw [← coeffTrim_val p, h, Coeff.val_nil]
  · induction p with
    | nil => intro _; rfl
    | cons r rs ih =>
      intro h
      have h0 : RatCode.val r = 0 := by
        have := congrArg (Polynomial.eval 0) h
        simpa [Coeff.val_cons] using this
      have hrs : Coeff.val rs = 0 := by
        rw [Coeff.val_cons, h0, map_zero, zero_add] at h
        exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
      simp [coeffTrim_cons, coeffTrimStep, ih hrs, (ratIsZero_iff r).mpr h0]

def coeffIsZero (p : Coeff) : Bool := (coeffTrim p).isEmpty

theorem coeffIsZero_iff (p : Coeff) : coeffIsZero p = true ↔ Coeff.val p = 0 := by
  simp [coeffIsZero, List.isEmpty_iff, coeffTrim_eq_nil_iff]

/-- A `Coeff` list is trimmed iff it has no trailing zeros and every entry is normalized. -/
private def IsTrimmed : Coeff → Prop
  | [] => True
  | [r] => ratIsZero r = false ∧ normRat r = r
  | r :: t :: ts => normRat r = r ∧ IsTrimmed (t :: ts)

private theorem normRat_idem (r : RatCode) : normRat (normRat r) = normRat r := by
  unfold normRat
  by_cases h0 : (r.2 == 0 || r.1 == 0) = true
  · rw [ite_eq_left h0]
    norm_num
  · rw [ite_eq_right h0]
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0
    obtain ⟨hb, ha⟩ := h0
    set g := Nat.gcd r.1.natAbs r.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
    have hdiv_b : r.2 / g ≠ 0 := by
      have hle : g ≤ r.2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) (Nat.gcd_dvd_right _ _)
      exact (Nat.div_pos hle hg_pos).ne'
    have hdiv_a : r.1 / (g : ℤ) ≠ 0 := by
      intro hz
      obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left r.1.natAbs r.2)
      rw [hk, Int.mul_ediv_cancel_left _ (by exact_mod_cast hg_pos.ne')] at hz
      apply ha; rw [hk, hz, mul_zero]
    have hcop : Nat.gcd (r.1 / (g : ℤ)).natAbs (r.2 / g) = 1 := by
      have habs : (r.1 / (g : ℤ)).natAbs = r.1.natAbs / g := by
        rw [Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr (Nat.gcd_dvd_left r.1.natAbs r.2)),
          Int.natAbs_natCast]
      rw [habs]
      exact (Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one
    simp [hdiv_b, hdiv_a, hcop]

private theorem isTrimmed_coeffTrim (p : Coeff) : IsTrimmed (coeffTrim p) := by
  induction p with
  | nil => exact trivial
  | cons r rs ih =>
    rw [coeffTrim_cons]
    unfold coeffTrimStep
    cases h : coeffTrim rs with
    | nil =>
      by_cases hz : ratIsZero r = true
      · simp [hz, IsTrimmed]
      · have hnr : ratIsZero (normRat r) = false := by
          cases h' : ratIsZero (normRat r)
          · rfl
          · exfalso
            have hv := (ratIsZero_iff (normRat r)).mp h'
            rw [normRat_val] at hv
            exact hz ((ratIsZero_iff r).mpr hv)
        simp [hz, IsTrimmed, hnr, normRat_idem]
    | cons t ts =>
      rw [h] at ih
      exact ⟨normRat_idem r, ih⟩

private theorem coeffTrim_of_isTrimmed {p : Coeff} (hp : IsTrimmed p) : coeffTrim p = p := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil =>
      obtain ⟨hz, hn⟩ := hp
      simp [coeffTrim_cons, coeffTrim_nil, coeffTrimStep, hz, hn]
    | cons t ts =>
      obtain ⟨hn, ht⟩ := hp
      rw [coeffTrim_cons, ih ht]
      simp [coeffTrimStep, hn]

theorem coeffTrim_idem (p : Coeff) : coeffTrim (coeffTrim p) = coeffTrim p :=
  coeffTrim_of_isTrimmed (isTrimmed_coeffTrim p)

theorem coeffTrim_length_eq_natDegree_succ {p : Coeff} (hne : Coeff.val p ≠ 0) :
    (coeffTrim p).length = (Coeff.val p).natDegree + 1 := by
  induction p with
  | nil => exact absurd Coeff.val_nil hne
  | cons a rs ih =>
    rw [coeffTrim_cons]
    unfold coeffTrimStep
    cases h : coeffTrim rs with
    | nil =>
      have hrs : Coeff.val rs = 0 := (coeffTrim_eq_nil_iff rs).mp h
      have ha : RatCode.val a ≠ 0 := by
        intro ha0
        apply hne
        simp [Coeff.val_cons, ha0, hrs]
      have hz : ratIsZero a = false := by
        cases h' : ratIsZero a
        · rfl
        · exact absurd ((ratIsZero_iff a).mp h') ha
      simp [hz, Coeff.val_cons, hrs]
    | cons t ts =>
      have hrs : Coeff.val rs ≠ 0 := by
        intro hz
        have := (coeffTrim_eq_nil_iff rs).mpr hz
        rw [h] at this
        exact List.cons_ne_nil _ _ this
      have hlen : (t :: ts).length = (Coeff.val rs).natDegree + 1 := by
        rw [← h]; exact ih hrs
      simp only [List.length_cons, hlen, Coeff.val_cons]
      have hdeg_pos : 0 < (Polynomial.X * Coeff.val rs).natDegree := by
        rw [Polynomial.natDegree_X_mul hrs]; omega
      have hlt : (Polynomial.C (RatCode.val a)).degree < (Polynomial.X * Coeff.val rs).degree :=
        lt_of_le_of_lt Polynomial.degree_C_le (by
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hrs)]
          exact_mod_cast hdeg_pos)
      rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, Polynomial.natDegree_X_mul hrs]

def coeffAdd : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => ratAdd a b :: coeffAdd p q

theorem coeffAdd_val (p q : Coeff) : Coeff.val (coeffAdd p q) = Coeff.val p + Coeff.val q := by
  induction p generalizing q with
  | nil => simp [coeffAdd, Coeff.val_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [coeffAdd, Coeff.val_nil]
    | cons b q =>
      simp only [coeffAdd, Coeff.val_cons, ih, ratAdd_val, map_add]
      ring

def coeffNeg (p : Coeff) : Coeff := p.map ratNeg

theorem coeffNeg_val (p : Coeff) : Coeff.val (coeffNeg p) = -Coeff.val p := by
  induction p with
  | nil => simp [coeffNeg, Coeff.val_nil]
  | cons a p ih =>
    simp only [coeffNeg, List.map_cons, Coeff.val_cons, ratNeg_val, map_neg]
    change _ + _ * Coeff.val (coeffNeg p) = _
    rw [ih]; ring

def coeffSub (p q : Coeff) : Coeff := coeffAdd p (coeffNeg q)

theorem coeffSub_val (p q : Coeff) : Coeff.val (coeffSub p q) = Coeff.val p - Coeff.val q := by
  simp [coeffSub, coeffAdd_val, coeffNeg_val, sub_eq_add_neg]

def coeffScale (c : RatCode) (p : Coeff) : Coeff := p.map (ratMul c)

theorem coeffScale_val (c : RatCode) (p : Coeff) :
    Coeff.val (coeffScale c p) = Polynomial.C (RatCode.val c) * Coeff.val p := by
  induction p with
  | nil => simp [coeffScale, Coeff.val_nil]
  | cons a p ih =>
    simp only [coeffScale, List.map_cons, Coeff.val_cons, ratMul_val, map_mul]
    change _ + _ * Coeff.val (coeffScale c p) = _
    rw [ih]; ring

def coeffShift (k : ℕ) (p : Coeff) : Coeff := List.replicate k (0, 1) ++ p

theorem coeffShift_val (k : ℕ) (p : Coeff) :
    Coeff.val (coeffShift k p) = Polynomial.X ^ k * Coeff.val p := by
  induction k with
  | zero => simp [coeffShift]
  | succ k ih =>
    simp only [coeffShift, List.replicate_succ, List.cons_append, Coeff.val_cons]
    have h0 : RatCode.val ((0 : ℤ), (1 : ℕ)) = 0 := by
      simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
    rw [h0, map_zero, zero_add]
    change Polynomial.X * Coeff.val (coeffShift k p) = _
    rw [ih, pow_succ']; ring

def coeffMul : Coeff → Coeff → Coeff
  | [], _ => []
  | a :: p, q => coeffAdd (coeffScale a q) (coeffShift 1 (coeffMul p q))

theorem coeffMul_val (p q : Coeff) : Coeff.val (coeffMul p q) = Coeff.val p * Coeff.val q := by
  induction p with
  | nil => simp [coeffMul, Coeff.val_nil]
  | cons a p ih =>
    simp only [coeffMul, coeffAdd_val, coeffScale_val, coeffShift_val, pow_one, ih, Coeff.val_cons]
    ring

def coeffPow (p : Coeff) : ℕ → Coeff
  | 0 => [(1, 1)]
  | n + 1 => coeffMul p (coeffPow p n)

theorem coeffPow_val (p : Coeff) (n : ℕ) : Coeff.val (coeffPow p n) = Coeff.val p ^ n := by
  induction n with
  | zero =>
    simp [coeffPow, Coeff.val_cons, Coeff.val_nil, RatCode.val,
      OAI.NumberTheory.Transcendence.Effective.decodeRat]
  | succ n ih => simp [coeffPow, coeffMul_val, ih, pow_succ']

/-- Leading coefficient of a trimmed `Coeff` (`(0, 1)` if empty). -/
def coeffLead : Coeff → RatCode
  | [] => (0, 1)
  | [a] => a
  | _ :: rs => coeffLead rs

private theorem coeffLead_val_of_isTrimmed {p : Coeff} (hp : IsTrimmed p) (hne : p ≠ []) :
    RatCode.val (coeffLead p) = (Coeff.val p).leadingCoeff := by
  induction p with
  | nil => contradiction
  | cons a rs ih =>
    cases rs with
    | nil =>
      simp [coeffLead, Coeff.val_cons, Coeff.val_nil]
    | cons b bs =>
      obtain ⟨_, ht⟩ := hp
      have hlead : RatCode.val (coeffLead (b :: bs)) = (Coeff.val (b :: bs)).leadingCoeff :=
        ih ht (List.cons_ne_nil _ _)
      have hnz : Coeff.val (b :: bs) ≠ 0 := by
        intro hz
        have := (coeffTrim_eq_nil_iff (b :: bs)).mpr hz
        rw [coeffTrim_of_isTrimmed ht] at this
        exact List.cons_ne_nil _ _ this
      simp only [coeffLead, hlead]
      symm
      rw [Coeff.val_cons]
      have hdeg_pos : 0 < (Polynomial.X * Coeff.val (b :: bs)).natDegree := by
        rw [Polynomial.natDegree_X_mul hnz]; omega
      rw [Polynomial.leadingCoeff_add_of_degree_lt]
      · simp [Polynomial.leadingCoeff_mul]
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hnz)]
          exact_mod_cast hdeg_pos)

/-- Polynomial Euclidean remainder `p mod q` over `ℚ[X]`, with fuel `p.length`. -/
def coeffModAux (qt : Coeff) (lqInv : RatCode) : ℕ → Coeff → Coeff
  | 0, p => coeffTrim p
  | fuel + 1, p =>
    let pt := coeffTrim p
    if pt.length < qt.length then pt
    else
      let shift := pt.length - qt.length
      let c := ratMul (coeffLead pt) lqInv
      let p' := coeffSub pt (coeffShift shift (coeffScale c qt))
      coeffModAux qt lqInv fuel p'

/-- Compute remainder of `p` modulo `q` over `ℚ[X]`. -/
def coeffMod (p q : Coeff) : Coeff :=
  let qt := coeffTrim q
  if qt.isEmpty then coeffTrim p
  else
    let pt := coeffTrim p
    let lqInv := ratInv (coeffLead qt)
    coeffModAux qt lqInv pt.length pt

private theorem coeffModAux_spec (qt : Coeff) (hq : IsTrimmed qt) (hqne : Coeff.val qt ≠ 0)
    (lqInv : RatCode) (hlq : RatCode.val lqInv = (Coeff.val qt).leadingCoeff⁻¹)
    (fuel : ℕ) (p : Coeff) (hf : (coeffTrim p).length ≤ fuel) :
    let r := Coeff.val (coeffModAux qt lqInv fuel p)
    Coeff.val qt ∣ (Coeff.val p - r) ∧ r.degree < (Coeff.val qt).degree := by
  induction fuel generalizing p with
  | zero =>
    have hpt : coeffTrim p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)
    have hp0 : Coeff.val p = 0 := (coeffTrim_eq_nil_iff p).mp hpt
    refine ⟨?_, ?_⟩
    · simp [coeffModAux, hpt, hp0, Coeff.val_nil]
    · simp only [coeffModAux, hpt, Coeff.val_nil, Polynomial.degree_zero]
      rw [Polynomial.degree_eq_natDegree hqne]
      exact WithBot.bot_lt_coe _
  | succ fuel ih =>
    simp only [coeffModAux]
    have hq_len : qt.length = (Coeff.val qt).natDegree + 1 := by
      have := coeffTrim_length_eq_natDegree_succ hqne
      rwa [coeffTrim_of_isTrimmed hq] at this
    by_cases hlt : (coeffTrim p).length < qt.length
    · simp only [hlt, ↓reduceIte, coeffTrim_val]
      refine ⟨by simp, ?_⟩
      by_cases hp0 : Coeff.val p = 0
      · rw [hp0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hqne]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hqne]
        have hp_len := coeffTrim_length_eq_natDegree_succ hp0
        exact_mod_cast (by omega : (Coeff.val p).natDegree < (Coeff.val qt).natDegree)
    · simp only [hlt, ↓reduceIte]
      set pt := coeffTrim p
      have hpt_ne_list : pt ≠ [] := by
        intro h; rw [h] at hlt; exact hlt (by simp; omega)
      have hpt_ne : Coeff.val pt ≠ 0 := by
        intro hz
        have := (coeffTrim_eq_nil_iff pt).mpr hz
        rw [coeffTrim_idem] at this
        exact hpt_ne_list this
      have hp_len : pt.length = (Coeff.val pt).natDegree + 1 := by
        have := coeffTrim_length_eq_natDegree_succ hpt_ne
        rwa [coeffTrim_idem] at this
      set shift := pt.length - qt.length
      set c := ratMul (coeffLead pt) lqInv
      set p' := coeffSub pt (coeffShift shift (coeffScale c qt))
      have hp'_val : Coeff.val p' = Coeff.val pt - Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt := by
        simp [p', coeffSub_val, coeffShift_val, coeffScale_val]
        ring
      have hlead_pt : RatCode.val (coeffLead pt) = (Coeff.val pt).leadingCoeff :=
        coeffLead_val_of_isTrimmed (isTrimmed_coeffTrim p) hpt_ne_list
      have hc_val : RatCode.val c = (Coeff.val pt).leadingCoeff * (Coeff.val qt).leadingCoeff⁻¹ := by
        simp [c, ratMul_val, hlq, hlead_pt]
      have hp'_deg : (coeffTrim p').length < pt.length := by
        by_cases hp'0 : Coeff.val p' = 0
        · rw [(coeffTrim_eq_nil_iff p').mpr hp'0]; simp; omega
        · rw [coeffTrim_length_eq_natDegree_succ hp'0, hp_len]
          suffices (Coeff.val p').natDegree < (Coeff.val pt).natDegree by omega
          have hqlead : (Coeff.val qt).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
          have hplead : (Coeff.val pt).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpt_ne
          have hcne : RatCode.val c ≠ 0 := by rw [hc_val]; exact mul_ne_zero hplead (inv_ne_zero hqlead)
          have hsub_ne : Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt ≠ 0 :=
            mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hcne) (pow_ne_zero _ Polynomial.X_ne_zero)) hqne
          have hsub_deg : (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).natDegree = (Coeff.val pt).natDegree := by
            rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hcne) (pow_ne_zero _ Polynomial.X_ne_zero)) hqne,
              Polynomial.natDegree_C_mul hcne, Polynomial.natDegree_X_pow]
            omega
          have hsub_lead : (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).leadingCoeff = (Coeff.val pt).leadingCoeff := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              Polynomial.leadingCoeff_X_pow, mul_one, hc_val, mul_assoc, inv_mul_cancel₀ hqlead, mul_one]
          have hdeg_le : (Coeff.val p').degree ≤ (Coeff.val pt).degree := by
            rw [hp'_val]
            calc (Coeff.val pt - Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).degree
                ≤ max (Coeff.val pt).degree (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).degree :=
                  Polynomial.degree_sub_le _ _
              _ = (Coeff.val pt).degree := by
                  rw [Polynomial.degree_eq_natDegree hpt_ne, Polynomial.degree_eq_natDegree hsub_ne,
                    hsub_deg, max_self]
          have hcoeff_zero : (Coeff.val p').coeff (Coeff.val pt).natDegree = 0 := by
            rw [hp'_val, Polynomial.coeff_sub]
            have h1 : (Coeff.val pt).coeff (Coeff.val pt).natDegree = (Coeff.val pt).leadingCoeff := rfl
            have h2 : (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).coeff (Coeff.val pt).natDegree =
                (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).leadingCoeff := by
              rw [← hsub_deg]; rfl
            rw [h1, h2, hsub_lead, sub_self]
          have hlt_deg : (Coeff.val p').degree < (Coeff.val pt).degree := by
            refine lt_of_le_of_ne hdeg_le fun heq => ?_
            have hle_lead : (Coeff.val p').leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'0
            have hnd : (Coeff.val p').natDegree = (Coeff.val pt).natDegree :=
              Polynomial.natDegree_eq_of_degree_eq heq
            rw [Polynomial.leadingCoeff, hnd, hcoeff_zero] at hle_lead
            exact hle_lead rfl
          rw [Polynomial.degree_eq_natDegree hp'0, Polynomial.degree_eq_natDegree hpt_ne] at hlt_deg
          exact_mod_cast hlt_deg
      obtain ⟨hdvd, hdeg⟩ := ih p' (by omega)
      refine ⟨?_, hdeg⟩
      have hd1 : Coeff.val qt ∣ (Coeff.val p - Coeff.val p') := by
        refine ⟨Polynomial.C (RatCode.val c) * Polynomial.X ^ shift, ?_⟩
        rw [hp'_val, ← coeffTrim_val p]; ring
      simpa [sub_add_sub_cancel] using dvd_add hd1 hdvd

/-- Exact soundness of `coeffMod` modulo `q`: difference is divisible by `q` and degree is `< deg q`. -/
theorem coeffMod_dvd_and_degree {p q : Coeff} (hqne : Coeff.val q ≠ 0) :
    Coeff.val q ∣ (Coeff.val p - Coeff.val (coeffMod p q)) ∧
    (Coeff.val (coeffMod p q)).degree < (Coeff.val q).degree := by
  unfold coeffMod
  have hqt_ne : Coeff.val (coeffTrim q) ≠ 0 := by rwa [coeffTrim_val]
  have hqt_nonempty : (coeffTrim q).isEmpty = false := by
    cases h : (coeffTrim q).isEmpty
    · rfl
    · exfalso; exact hqt_ne (by rw [List.isEmpty_iff.mp h, Coeff.val_nil])
  have hqt_list : coeffTrim q ≠ [] := by
    intro h; exact hqt_ne (by rw [h, Coeff.val_nil])
  have hlq : RatCode.val (ratInv (coeffLead (coeffTrim q))) = (Coeff.val (coeffTrim q)).leadingCoeff⁻¹ := by
    rw [ratInv_val, coeffLead_val_of_isTrimmed (isTrimmed_coeffTrim q) hqt_list]
  simp only [hqt_nonempty, Bool.false_eq_true, ↓reduceIte]
  have hspec := coeffModAux_spec (coeffTrim q) (isTrimmed_coeffTrim q) hqt_ne _ hlq
    (coeffTrim p).length (coeffTrim p) (by rw [coeffTrim_idem])
  rwa [coeffTrim_val, coeffTrim_val] at hspec

theorem coeffMod_val_eq_zero_iff_dvd {p q : Coeff} (hqne : Coeff.val q ≠ 0) :
    Coeff.val (coeffMod p q) = 0 ↔ Coeff.val q ∣ Coeff.val p := by
  obtain ⟨hdvd, hdeg⟩ := coeffMod_dvd_and_degree (p := p) hqne
  constructor
  · intro h0; simpa [h0] using hdvd
  · intro hp
    have hr : Coeff.val q ∣ Coeff.val (coeffMod p q) := by
      have := dvd_sub hp hdvd
      simpa using this
    by_contra hne
    exact not_le_of_gt hdeg (Polynomial.degree_le_of_dvd hr hne)

/-- Key soundness lemma: when `q.Represents α`, `coeffIsZero (coeffMod c q) = true ↔ c.eval α = 0`. -/
theorem coeffIsZero_coeffMod_iff {K : Type} [Field K] [NumberField K] {q : Coeff} {α : K}
    (hq : q.Represents α) (c : Coeff) :
    coeffIsZero (coeffMod c q) = true ↔ Coeff.eval c α = 0 := by
  have hqne : Coeff.val q ≠ 0 := by
    rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  rw [coeffIsZero_iff, coeffMod_val_eq_zero_iff_dvd hqne, Coeff.eval_eq, hq.1,
    minpoly.dvd_iff]

/-- Modulo `q.Represents α`, `coeffMod c q` evaluates to the same element as `c`. -/
theorem coeffMod_eval_eq {K : Type} [Field K] [NumberField K] {q : Coeff} {α : K}
    (hq : q.Represents α) (c : Coeff) :
    Coeff.eval (coeffMod c q) α = Coeff.eval c α := by
  have hqne : Coeff.val q ≠ 0 := by
    rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  obtain ⟨⟨k, hk⟩, _⟩ := coeffMod_dvd_and_degree (p := c) hqne
  rw [Coeff.eval_eq, Coeff.eval_eq]
  have hsub : Polynomial.aeval α (Coeff.val c) - Polynomial.aeval α (Coeff.val (coeffMod c q)) = 0 := by
    rw [← map_sub, hk, map_mul, hq.1, minpoly.aeval, zero_mul]
  exact (sub_eq_zero.mp hsub).symm

/-! ## Canonical multivariate polynomial codes (`Poly`) -/

/-- Insert a natural number into a sorted list. -/
def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

/-- Sort a monomial index list in ascending order. -/
def sortMon : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortMon xs)

theorem sortMon_perm (m : List ℕ) : (sortMon m).Perm m := by
  induction m with
  | nil => exact .nil
  | cons x xs ih =>
    have h1 : ∀ l : List ℕ, (insertNat x l).Perm (x :: l) := by
      intro l
      induction l with
      | nil => exact .refl _
      | cons y ys ihy =>
        simp only [insertNat]
        split
        · exact .refl _
        · exact (List.Perm.cons y ihy).trans (List.Perm.swap x y ys)
    exact (h1 (sortMon xs)).trans (ih.cons x)

/-- Lexicographic comparison of two `List ℕ` monomials. -/
def lexLt : List ℕ → List ℕ → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if y < x then false else lexLt xs ys
  | _, _ => false

/-- Merge a single normalized term `(m, c)` into a sorted, deduplicated term list. -/
def insertTerm (m : List ℕ) (c : Coeff) : Poly → Poly
  | [] => if coeffIsZero c then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := coeffTrim (coeffAdd c c')
      if coeffIsZero s then rest else (m', s) :: rest
    else if lexLt m m' then
      if coeffIsZero c then (m', c') :: rest else (m, c) :: (m', c') :: rest
    else
      (m', c') :: insertTerm m c rest

/-- Normalize a `Poly` modulo `q` over `Fin n`. -/
def polyNorm (q : Coeff) (n : ℕ) (p : Poly) : Poly :=
  p.foldr (fun z acc =>
    if z.1.all (· < n) then
      insertTerm (sortMon z.1) (coeffMod z.2 q) acc
    else acc) []

/-- Exact equality test modulo `q` over `Fin n`. -/
def polyNormalEq (q : Coeff) (n : ℕ) (p₁ p₂ : Poly) : Bool :=
  polyNorm q n p₁ == polyNorm q n p₂

/-- Exact polynomial addition (normalized). -/
def polyAdd (q : Coeff) (n : ℕ) (p₁ p₂ : Poly) : Poly :=
  polyNorm q n (p₁ ++ p₂)

/-- Exact polynomial negation. -/
def polyNeg (p : Poly) : Poly :=
  p.map fun z => (z.1, coeffNeg z.2)

/-- Exact polynomial subtraction (normalized). -/
def polySub (q : Coeff) (n : ℕ) (p₁ p₂ : Poly) : Poly :=
  polyNorm q n (p₁ ++ polyNeg p₂)

/-- Exact polynomial multiplication. -/
def polyMulRaw (p₁ p₂ : Poly) : Poly :=
  p₁.flatMap fun z₁ => p₂.map fun z₂ => (z₁.1 ++ z₂.1, coeffMul z₁.2 z₂.2)

def polyMul (q : Coeff) (n : ℕ) (p₁ p₂ : Poly) : Poly :=
  polyNorm q n (polyMulRaw p₁ p₂)

/-- Constant polynomial code from a `Coeff`. -/
def polyConst (c : Coeff) : Poly := [([], c)]

/-- One polynomial code. -/
def polyOne : Poly := [([], [(1, 1)])]

/-- Formal partial derivative with respect to variable `k`. -/
def monDeriv (k : ℕ) : List ℕ → Poly
  | [] => []
  | i :: is =>
    let rest := (monDeriv k is).map fun z => (i :: z.1, z.2)
    if i == k then (is, [(1, 1)]) :: rest else rest

def polyPartialDeriv (k : ℕ) (p : Poly) : Poly :=
  p.flatMap fun z => (monDeriv k z.1).map fun w => (w.1, coeffMul z.2 w.2)

/-- Substitute `1` for variable `i` (dehomogenize on standard chart `i`). -/
def polyDehomogenize (i : ℕ) (p : Poly) : Poly :=
  p.map fun z => (z.1.filter (· != i), z.2)

/-- Evaluate a `Coeff` at a `Coeff` modulo `q` (for field embedding `K ↪ L`). -/
def coeffSubst (emb q : Coeff) (c : Coeff) : Coeff :=
  coeffMod (c.foldr (fun r acc => coeffAdd [normRat r] (coeffMul emb acc)) []) q

/-- Base-change a list of polynomials from `K` to `L` along `emb : K ↪ L`. -/
def baseChangeCurve (emb qL : Coeff) (Fs : List Poly) : List Poly :=
  Fs.map fun p => p.map fun z => (z.1, coeffSubst emb qL z.2)

/-- Evaluate a univariate polynomial `g : List Coeff` at a `Coeff` `x` modulo `q`. -/
def evalUnivarMod (q : Coeff) (g : List Coeff) (x : Coeff) : Coeff :=
  coeffMod (g.foldr (fun c acc => coeffAdd c (coeffMul x acc)) []) q

/-! ## Soundness of multivariate polynomial operations -/

section Soundness

variable {K : Type} [Field K] [NumberField K]

private noncomputable def monVal (n : ℕ) (_α : K) (m : List ℕ) : MvPolynomial (Fin n) K :=
  (m.map fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0).prod

omit [NumberField K] in
private theorem polyVal_nil (α : K) (n : ℕ) : Poly.val ([] : Poly) α n = 0 := rfl

omit [NumberField K] in
private theorem polyVal_cons (z : List ℕ × Coeff) (p : Poly) (α : K) (n : ℕ) :
    Poly.val (z :: p) α n = MvPolynomial.C (Coeff.eval z.2 α) * monVal n α z.1 + Poly.val p α n := rfl

private theorem coeffAdd_eval (p q : Coeff) (α : K) :
    Coeff.eval (coeffAdd p q) α = Coeff.eval p α + Coeff.eval q α := by
  rw [Coeff.eval_eq, coeffAdd_val, map_add, ← Coeff.eval_eq, ← Coeff.eval_eq]

private theorem coeffNeg_eval (p : Coeff) (α : K) :
    Coeff.eval (coeffNeg p) α = -Coeff.eval p α := by
  rw [Coeff.eval_eq, coeffNeg_val, map_neg, ← Coeff.eval_eq]

private theorem coeffMul_eval (p q : Coeff) (α : K) :
    Coeff.eval (coeffMul p q) α = Coeff.eval p α * Coeff.eval q α := by
  rw [Coeff.eval_eq, coeffMul_val, map_mul, ← Coeff.eval_eq, ← Coeff.eval_eq]

private theorem coeffTrim_eval (p : Coeff) (α : K) :
    Coeff.eval (coeffTrim p) α = Coeff.eval p α := by
  rw [Coeff.eval_eq, coeffTrim_val, ← Coeff.eval_eq]

private theorem coeffEval_zero_of_isZero {c : Coeff} (hz : coeffIsZero c = true) (α : K) :
    Coeff.eval c α = 0 := by
  rw [Coeff.eval_eq, (coeffIsZero_iff c).mp hz, map_zero]

omit [NumberField K] in
private theorem monVal_perm (n : ℕ) (α : K) {m₁ m₂ : List ℕ} (h : m₁.Perm m₂) :
    monVal n α m₁ = monVal n α m₂ :=
  (h.map _).prod_eq

omit [NumberField K] in
private theorem monVal_eq_zero_of_not_all_lt {n : ℕ} {α : K} {m : List ℕ}
    (h : m.all (· < n) = false) : monVal n α m = 0 := by
  unfold monVal
  obtain ⟨i, hi, hlt⟩ : ∃ i ∈ m, ¬ i < n := by
    rw [List.all_eq_false] at h
    obtain ⟨i, hi, hfi⟩ := h
    exact ⟨i, hi, by simpa using hfi⟩
  exact List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, by simp [hlt]⟩)

private theorem insertTerm_val (m : List ℕ) (c : Coeff) (p : Poly) (α : K) (n : ℕ) :
    Poly.val (insertTerm m c p) α n = MvPolynomial.C (Coeff.eval c α) * monVal n α m + Poly.val p α n := by
  induction p with
  | nil =>
    simp only [insertTerm, polyVal_nil, add_zero]
    by_cases hz : coeffIsZero c = true
    · simp [hz, polyVal_nil, coeffEval_zero_of_isZero hz]
    · simp [hz, polyVal_cons, polyVal_nil]
  | cons z rest ih =>
    obtain ⟨m', c'⟩ := z
    simp only [insertTerm]
    by_cases hm : (m == m') = true
    · have hmm : m = m' := beq_iff_eq.mp hm
      subst hmm
      simp only [hm, ↓reduceIte]
      set s := coeffTrim (coeffAdd c c')
      have hs_eval : Coeff.eval s α = Coeff.eval c α + Coeff.eval c' α := by
        simp [s, coeffTrim_eval, coeffAdd_eval]
      by_cases hsz : coeffIsZero s = true
      · simp only [hsz, ↓reduceIte, polyVal_cons]
        have hsum : Coeff.eval c α + Coeff.eval c' α = 0 := by
          rw [← hs_eval, coeffEval_zero_of_isZero hsz]
        rw [← add_assoc, ← add_mul, ← map_add, hsum, map_zero, zero_mul, zero_add]
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte, polyVal_cons, hs_eval, map_add, add_mul, add_assoc]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : lexLt m m' = true
      · simp only [hlt, ↓reduceIte]
        by_cases hz : coeffIsZero c = true
        · simp [hz, polyVal_cons, coeffEval_zero_of_isZero hz]
        · simp [hz, polyVal_cons]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, polyVal_cons, ih]
        ring

/-- Modulo `q.Represents α`, `polyNorm q n p` has the exact same value as `p`. -/
theorem polyNorm_val {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p : Poly) :
    Poly.val (polyNorm q n p) α n = Poly.val p α n := by
  induction p with
  | nil => rfl
  | cons z rest ih =>
    simp only [polyNorm, List.foldr_cons]
    change Poly.val (if z.1.all (· < n) then insertTerm (sortMon z.1) (coeffMod z.2 q) (polyNorm q n rest)
      else polyNorm q n rest) α n = _
    by_cases ha : z.1.all (· < n) = true
    · simp only [ha, ↓reduceIte, insertTerm_val, ih, polyVal_cons]
      rw [coeffMod_eval_eq hq, monVal_perm n α (sortMon_perm z.1)]
    · have hf : z.1.all (· < n) = false := Bool.eq_false_iff.mpr ha
      simp [ha, ih, polyVal_cons, monVal_eq_zero_of_not_all_lt hf]

/-- Soundness of `polyNormalEq`: if `polyNormalEq q n p₁ p₂ = true` and `q.Represents α`,
then `p₁.val α n = p₂.val α n`. -/
theorem polyNormalEq_sound {q : Coeff} {α : K} (hq : q.Represents α) {n : ℕ} {p₁ p₂ : Poly}
    (h : polyNormalEq q n p₁ p₂ = true) : p₁.val α n = p₂.val α n := by
  have heq : polyNorm q n p₁ = polyNorm q n p₂ := by
    exact beq_iff_eq.mp h
  rw [← polyNorm_val hq n p₁, ← polyNorm_val hq n p₂, heq]

theorem polyAdd_val {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p₁ p₂ : Poly) :
    (polyAdd q n p₁ p₂).val α n = p₁.val α n + p₂.val α n := by
  rw [polyAdd, polyNorm_val hq]
  simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly]

theorem polyNeg_val (n : ℕ) (p : Poly) (α : K) :
    (polyNeg p).val α n = -p.val α n := by
  induction p with
  | nil => simp [polyNeg, polyVal_nil]
  | cons z rest ih =>
    simp only [polyNeg, List.map_cons, polyVal_cons, coeffNeg_eval, map_neg, neg_mul]
    change _ + (polyNeg rest).val α n = _
    rw [ih]; ring

theorem polySub_val {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p₁ p₂ : Poly) :
    (polySub q n p₁ p₂).val α n = p₁.val α n - p₂.val α n := by
  rw [polySub, polyNorm_val hq]
  have happ : (p₁ ++ polyNeg p₂).val α n = p₁.val α n + (polyNeg p₂).val α n := by
    simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly]
  rw [happ, polyNeg_val, sub_eq_add_neg]

private theorem polyMulRaw_val (n : ℕ) (p₁ p₂ : Poly) (α : K) :
    (polyMulRaw p₁ p₂).val α n = p₁.val α n * p₂.val α n := by
  have happ : ∀ a b : Poly, (a ++ b).val α n = a.val α n + b.val α n := fun a b => by
    simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly]
  have hrow : ∀ (z₁ : List ℕ × Coeff) (l : Poly),
      Poly.val (l.map fun z₂ => (z₁.1 ++ z₂.1, coeffMul z₁.2 z₂.2)) α n =
      (MvPolynomial.C (Coeff.eval z₁.2 α) * monVal n α z₁.1) * l.val α n := by
    intro z₁ l
    induction l with
    | nil => simp [polyVal_nil]
    | cons z₂ r₂ ih₂ =>
      simp only [List.map_cons, polyVal_cons, mul_add, coeffMul_eval, map_mul, ih₂]
      congr 1
      have hmon : monVal n α (z₁.1 ++ z₂.1) = monVal n α z₁.1 * monVal n α z₂.1 := by
        simp [monVal]
      rw [hmon]; ring
  induction p₁ with
  | nil => simp [polyMulRaw, polyVal_nil]
  | cons z₁ rest ih =>
    simp only [polyMulRaw, List.flatMap_cons, polyVal_cons, add_mul]
    rw [happ, hrow]
    exact congrArg _ ih

theorem polyMul_val {q : Coeff} {α : K} (hq : q.Represents α) (n : ℕ) (p₁ p₂ : Poly) :
    (polyMul q n p₁ p₂).val α n = p₁.val α n * p₂.val α n := by
  rw [polyMul, polyNorm_val hq, polyMulRaw_val]

theorem polyOne_val (n : ℕ) (α : K) : polyOne.val α n = 1 := by
  simp [polyOne, polyVal_cons, polyVal_nil, monVal, Coeff.eval_cons, Coeff.eval_nil]

omit [NumberField K] in
theorem polyConst_val (c : Coeff) (n : ℕ) (α : K) :
    (polyConst c).val α n = MvPolynomial.C (Coeff.eval c α) := by
  simp [polyConst, polyVal_cons, polyVal_nil, monVal]

omit [NumberField K] in
private theorem monDeriv_val {n k : ℕ} (hk : k < n) (m : List ℕ) (α : K) :
    (monDeriv k m).val α n = MvPolynomial.pderiv ⟨k, hk⟩ (monVal n α m) := by
  induction m with
  | nil => simp [monDeriv, monVal, polyVal_nil]
  | cons i is ih =>
    simp only [monDeriv]
    have hmap : ∀ (l : Poly),
        Poly.val (l.map fun z => (i :: z.1, z.2)) α n =
        (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) * Poly.val l α n := by
      intro l
      induction l with
      | nil => simp [polyVal_nil]
      | cons z rest ihr =>
        simp only [List.map_cons, polyVal_cons, ihr, mul_add]
        congr 1
        simp only [monVal, List.map_cons, List.prod_cons]
        ring
    have hm : monVal n α (i :: is) =
        (if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0) * monVal n α is := by
      simp [monVal]
    rw [hm, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases hik : (i == k) = true
    · have heq : i = k := beq_iff_eq.mp hik
      subst heq
      rw [ite_eq_left hik, polyVal_cons, hmap, ih]
      simp only [hk, ↓reduceDIte, Coeff.eval_cons, Coeff.eval_nil, mul_zero, add_zero,
        Int.cast_one, Nat.cast_one, div_one, map_one, one_mul, MvPolynomial.pderiv_X_self,
        mul_one]
      ring
    · have hne : i ≠ k := fun h => hik (beq_iff_eq.mpr h)
      rw [ite_eq_right hik, hmap, ih]
      have hd : MvPolynomial.pderiv (⟨k, hk⟩ : Fin n)
          (if h : i < n then MvPolynomial.X (R := K) ⟨i, h⟩ else 0) = 0 := by
        split
        · rename_i hi
          exact MvPolynomial.pderiv_X_of_ne (by intro h; exact hne (congrArg Fin.val h))
        · exact map_zero _
      rw [hd, mul_zero, add_zero]

theorem polyPartialDeriv_val {n k : ℕ} (hk : k < n) (p : Poly) (α : K) :
    (polyPartialDeriv k p).val α n = MvPolynomial.pderiv ⟨k, hk⟩ (p.val α n) := by
  induction p with
  | nil => simp [polyPartialDeriv, polyVal_nil]
  | cons z rest ih =>
    simp only [polyPartialDeriv, List.flatMap_cons, polyVal_cons, map_add]
    have happ : ∀ a b : Poly, (a ++ b).val α n = a.val α n + b.val α n := fun a b => by
      simp [Poly.val, OAI.NumberTheory.Transcendence.Effective.decodePoly]
    rw [happ, ← ih]
    congr 1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero, ← monDeriv_val hk]
    induction monDeriv k z.1 with
    | nil => simp [polyVal_nil]
    | cons w rw ihw =>
      simp only [List.map_cons, polyVal_cons, coeffMul_eval, map_mul, mul_add, ihw]
      ring

omit [NumberField K] in
theorem polyDehomogenize_val {n i : ℕ} (hi : i < n) (p : Poly) (α : K) :
    (polyDehomogenize i p).val α n =
    MvPolynomial.aeval (fun j : Fin n => if j.val = i then 1 else MvPolynomial.X j) (p.val α n) := by
  induction p with
  | nil => simp [polyDehomogenize, polyVal_nil]
  | cons z rest ih =>
    simp only [polyDehomogenize, List.map_cons, polyVal_cons, map_add]
    congr 1
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    congr 1
    unfold monVal
    induction z.1 with
    | nil => simp
    | cons j js ihj =>
      by_cases hji : j = i
      · subst hji
        simp [hi, ihj]
      · have hb : (j != i) = true := by simp [hji]
        simp only [List.filter_cons, hb, ↓reduceIte, List.map_cons, List.prod_cons, map_mul, ihj]
        congr 1
        split
        · simp [hji]
        · simp

theorem evalUnivarMod_eval {q : Coeff} {α : K} (hq : q.Represents α)
    (g : List Coeff) (x : Coeff) :
    Coeff.eval (evalUnivarMod q g x) α =
    (g.foldr (fun c acc => Coeff.eval c α + Coeff.eval x α * acc) 0) := by
  unfold evalUnivarMod
  rw [coeffMod_eval_eq hq]
  induction g with
  | nil => simp [Coeff.eval_nil]
  | cons c cs ih =>
    simp only [List.foldr_cons, coeffAdd_eval, coeffMul_eval, ih]

theorem coeffSubst_eval {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {emb qL : Coeff} {αK : K} {αL : L}
    (hqL : qL.Represents αL) (hemb : Coeff.eval emb αL = algebraMap K L αK) (c : Coeff) :
    Coeff.eval (coeffSubst emb qL c) αL = algebraMap K L (Coeff.eval c αK) := by
  unfold coeffSubst
  rw [coeffMod_eval_eq hqL]
  induction c with
  | nil => simp [Coeff.eval_nil]
  | cons r rs ih =>
    simp only [List.foldr_cons, coeffAdd_eval, coeffMul_eval, Coeff.eval_cons, Coeff.eval_nil,
      mul_zero, add_zero, map_add, map_mul, map_div₀, map_intCast, map_natCast, hemb, ih]
    congr 1
    have := normRat_val r
    simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat] at this
    have hL : ((normRat r).1 : L) / ((normRat r).2 : L) = ((r.1 : L) / (r.2 : L)) := by
      have := congrArg (algebraMap ℚ L) this
      simpa using this
    exact hL

end Soundness

/-! ## Additional helpers: homogeneous monomials, point evaluation, projective equality, `coeffInv` -/

/-- All degree-`d` monomials (as sorted variable index lists) in variables `{0, ..., n-1}`. -/
def homogMonomialLists : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, d + 1 =>
    homogMonomialLists n (d + 1) ++
    (homogMonomialLists (n + 1) d).map (fun m => n :: m)

/-- All degree-`d` monomials as `Poly` codes in `n` variables. -/
def homogMonomials (n d : ℕ) : List Poly :=
  (homogMonomialLists n d).map fun m => [(m, [(1, 1)])]

theorem homogMonomialLists_length_and_bound :
    ∀ {n d : ℕ} {m : List ℕ}, m ∈ homogMonomialLists n d →
      m.length = d ∧ ∀ i ∈ m, i < n
  | _, 0, m, hm => by
    simp only [homogMonomialLists, List.mem_singleton] at hm
    subst hm; exact ⟨rfl, by simp⟩
  | 0, _ + 1, _, hm => by
    simp [homogMonomialLists] at hm
  | n + 1, d + 1, m, hm => by
    simp only [homogMonomialLists, List.mem_append, List.mem_map] at hm
    rcases hm with h1 | ⟨m', hm', rfl⟩
    · obtain ⟨hlen, hbd⟩ := homogMonomialLists_length_and_bound h1
      exact ⟨hlen, fun i hi => Nat.lt_succ_of_lt (hbd i hi)⟩
    · obtain ⟨hlen, hbd⟩ := homogMonomialLists_length_and_bound hm'
      refine ⟨by simp [hlen], ?_⟩
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi'
      · exact Nat.lt_succ_self _
      · exact hbd i hi'

theorem replicate_mem_homogMonomialLists :
    ∀ {n i d : ℕ}, i < n → List.replicate d i ∈ homogMonomialLists n d
  | _, _, 0, _ => by simp [homogMonomialLists]
  | 0, _, _ + 1, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, d + 1, hi => by
    simp only [homogMonomialLists, List.mem_append, List.mem_map]
    by_cases h : i = n
    · subst h
      right
      exact ⟨List.replicate d i, replicate_mem_homogMonomialLists (Nat.lt_succ_self i), by
        simp [List.replicate_succ]⟩
    · left
      exact replicate_mem_homogMonomialLists (by omega)
termination_by n _ d _ => n + d

/-- Evaluate a `Poly` at a point `pt : List Coeff` modulo `q`. -/
def polyEvalAtPoint (q : Coeff) (f : Poly) (pt : List Coeff) : Coeff :=
  coeffMod (f.foldr (fun z acc =>
    let mv := z.1.foldr (fun i p => coeffMul (pt.getD i []) p) [(1, 1)]
    coeffAdd (coeffMul z.2 mv) acc) []) q

/-- Check whether two `List Coeff` vectors are nonzero and projectively equal mod `q`. -/
def polyScaledEq (q : Coeff) (u v : List Coeff) : Bool :=
  (u.length == v.length) &&
  (u.any fun c => !(coeffIsZero (coeffMod c q))) &&
  (v.any fun c => !(coeffIsZero (coeffMod c q))) &&
  (List.range u.length).all fun i =>
    (List.range v.length).all fun j =>
      coeffIsZero (coeffMod (coeffSub (coeffMul (u.getD i []) (v.getD j []))
        (coeffMul (u.getD j []) (v.getD i []))) q)

/-- Normalize a `Coeff` to be monic (or `[]` if zero). -/
def coeffMonic (p : Coeff) : Coeff :=
  let pt := coeffTrim p
  if pt.isEmpty then []
  else coeffScale (ratInv (coeffLead pt)) pt

/-- Polynomial Euclidean division returning `(quotient, remainder)`. -/
def coeffDivModAux (qt : Coeff) (lqInv : RatCode) : ℕ → Coeff → Coeff → Coeff × Coeff
  | 0, acc, p => (coeffTrim acc, coeffTrim p)
  | fuel + 1, acc, p =>
    let pt := coeffTrim p
    if pt.length < qt.length then (coeffTrim acc, pt)
    else
      let shift := pt.length - qt.length
      let c := ratMul (coeffLead pt) lqInv
      let term := coeffShift shift [c]
      let p' := coeffSub pt (coeffShift shift (coeffScale c qt))
      coeffDivModAux qt lqInv fuel (coeffAdd acc term) p'

def coeffDivMod (p q : Coeff) : Coeff × Coeff :=
  let qt := coeffTrim q
  if qt.isEmpty then ([], coeffTrim p)
  else
    let pt := coeffTrim p
    let lqInv := ratInv (coeffLead qt)
    coeffDivModAux qt lqInv pt.length [] pt

/-- Extended Euclidean algorithm over `ℚ[X]` returning `(g, s, t)` with `s*a + t*b = g`. -/
def coeffExtGcdAux : ℕ → Coeff → Coeff → Coeff × Coeff × Coeff → Coeff × Coeff × Coeff → Coeff × Coeff × Coeff
  | 0, _, _, old, _ => old
  | fuel + 1, a, b, (old_r, old_s, old_t), (r, s, t) =>
    if coeffIsZero r then (old_r, old_s, old_t)
    else
      let qr := coeffDivMod old_r r
      let q := qr.1
      let next_r := qr.2
      let next_s := coeffSub old_s (coeffMul q s)
      let next_t := coeffSub old_t (coeffMul q t)
      coeffExtGcdAux fuel a b (r, s, t) (next_r, next_s, next_t)

def coeffExtGcd (a b : Coeff) : Coeff × Coeff × Coeff :=
  let at_ := coeffTrim a
  let bt := coeffTrim b
  let res := coeffExtGcdAux (bt.length + 1) at_ bt (at_, [(1, 1)], []) (bt, [], [(1, 1)])
  let gt := coeffTrim res.1
  if gt.isEmpty then ([], [], [])
  else
    let inv := ratInv (coeffLead gt)
    (coeffScale inv gt, coeffScale inv res.2.1, coeffScale inv res.2.2)

/-- Modular inverse of `a` modulo `q` in `ℚ[X]/(q)`. -/
def coeffInv (q a : Coeff) : Coeff :=
  coeffMod (coeffExtGcd a q).2.1 q

section ExtraSoundness

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem homogMonomials_isHomogeneous (α : K) (n d : ℕ) :
    ∀ p ∈ homogMonomials n d, MvPolynomial.IsHomogeneous (p.val α n) d := by
  have hmon : ∀ (m : List ℕ), (∀ i ∈ m, i < n) →
      MvPolynomial.IsHomogeneous (monVal n α m) m.length := by
    intro m hbd
    induction m with
    | nil => simp [monVal, MvPolynomial.isHomogeneous_one]
    | cons i is ih =>
      have hi : i < n := hbd i (List.mem_cons_self ..)
      have hsub : MvPolynomial.IsHomogeneous (monVal n α is) is.length :=
        ih (fun j hj => hbd j (List.mem_cons_of_mem _ hj))
      have hcons : monVal n α (i :: is) = MvPolynomial.X ⟨i, hi⟩ * monVal n α is := by
        simp [monVal, hi]
      rw [hcons, List.length_cons]
      have hmul := (MvPolynomial.isHomogeneous_X K (⟨i, hi⟩ : Fin n)).mul hsub
      rwa [Nat.add_comm 1 is.length] at hmul
  intro p hp
  simp only [homogMonomials, List.mem_map] at hp
  obtain ⟨m, hm, rfl⟩ := hp
  obtain ⟨hlen, hbd⟩ := homogMonomialLists_length_and_bound hm
  rw [polyVal_cons, polyVal_nil, add_zero]
  have h1 : Coeff.eval [(1, 1)] α = 1 := by
    simp [Coeff.eval_cons, Coeff.eval_nil]
  rw [h1, map_one, one_mul, ← hlen]
  exact hmon m hbd

theorem polyEvalAtPoint_eval {q : Coeff} {α : K} (hq : q.Represents α)
    (f : Poly) (pt : List Coeff) (n : ℕ) (hlen : pt.length = n) :
    Coeff.eval (polyEvalAtPoint q f pt) α =
    MvPolynomial.eval (fun i : Fin n => Coeff.eval (pt.getD i.val []) α) (f.val α n) := by
  unfold polyEvalAtPoint
  rw [coeffMod_eval_eq hq]
  induction f with
  | nil => simp [Coeff.eval_nil, polyVal_nil]
  | cons z rest ih =>
    simp only [List.foldr_cons, coeffAdd_eval, coeffMul_eval, polyVal_cons, map_add, map_mul,
      MvPolynomial.eval_C, ih]
    congr 2
    unfold monVal
    induction z.1 with
    | nil => simp [Coeff.eval_cons, Coeff.eval_nil]
    | cons i is ihis =>
      simp only [List.foldr_cons, coeffMul_eval, List.map_cons, List.prod_cons, map_mul, ihis]
      congr 1
      by_cases hi : i < n
      · simp [hi]
      have hge : pt.length ≤ i := by omega
      have hnone : pt[i]? = none := List.getElem?_eq_none hge
      rw [List.getD_eq_getElem?_getD, hnone]
      simp [hi, Coeff.eval_nil]

theorem polyScaledEq_iff {q : Coeff} {α : K} (hq : q.Represents α) (u v : List Coeff) :
    polyScaledEq q u v = true ↔
    u.length = v.length ∧
    (∃ c ∈ u, Coeff.eval c α ≠ 0) ∧
    (∃ c ∈ v, Coeff.eval c α ≠ 0) ∧
    ∃ s : K, s ≠ 0 ∧ ∀ i : ℕ, i < u.length →
      Coeff.eval (u.getD i []) α = s * Coeff.eval (v.getD i []) α := by
  unfold polyScaledEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, coeffIsZero_coeffMod_iff hq, List.all_eq_true,
    List.mem_range]
  have hsub_eval : ∀ a b c d : Coeff,
      Coeff.eval (coeffSub (coeffMul a b) (coeffMul c d)) α =
      Coeff.eval a α * Coeff.eval b α - Coeff.eval c α * Coeff.eval d α := by
    intro a b c d
    rw [Coeff.eval_eq, coeffSub_val, map_sub, coeffMul_val, coeffMul_val, map_mul, map_mul]
    simp [Coeff.eval_eq]
  simp_rw [hsub_eval, sub_eq_zero]
  constructor
  · rintro ⟨⟨⟨hlen, ⟨cu, hcu, hcun⟩⟩, ⟨cv, hcv, hcvn⟩⟩, hcross⟩
    refine ⟨hlen, ⟨cu, hcu, hcun⟩, ⟨cv, hcv, hcvn⟩, ?_⟩
    obtain ⟨j₀, hj₀, hcv_eq⟩ := List.getElem_of_mem hcv
    have hvj₀_ne : Coeff.eval (v.getD j₀ []) α ≠ 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀]; simpa [hcv_eq] using hcvn
    let s : K := Coeff.eval (u.getD j₀ []) α / Coeff.eval (v.getD j₀ []) α
    have hs_eq : ∀ i, i < u.length → Coeff.eval (u.getD i []) α = s * Coeff.eval (v.getD i []) α := by
      intro i hi
      have hc := hcross i hi j₀ hj₀
      dsimp only [s]
      rw [div_mul_eq_mul_div, eq_div_iff hvj₀_ne]
      exact hc
    have hs_ne : s ≠ 0 := by
      intro hs0
      obtain ⟨i₀, hi₀, hcu_eq⟩ := List.getElem_of_mem hcu
      have hu_ne : Coeff.eval (u.getD i₀ []) α ≠ 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀]; simpa [hcu_eq] using hcun
      apply hu_ne
      rw [hs_eq i₀ hi₀, hs0, zero_mul]
    exact ⟨s, hs_ne, hs_eq⟩
  · rintro ⟨hlen, hu, hv, s, _, hscale⟩
    refine ⟨⟨⟨hlen, hu⟩, hv⟩, ?_⟩
    intro i hi j hj
    rw [hscale i hi, hscale j (hlen ▸ hj)]
    ring

private theorem coeffDivModAux_spec (qt : Coeff) (hq : IsTrimmed qt) (hqne : Coeff.val qt ≠ 0)
    (lqInv : RatCode) (hlq : RatCode.val lqInv = (Coeff.val qt).leadingCoeff⁻¹)
    (fuel : ℕ) (acc p : Coeff) (hf : (coeffTrim p).length ≤ fuel) :
    let res := coeffDivModAux qt lqInv fuel acc p
    Coeff.val acc * Coeff.val qt + Coeff.val p =
      Coeff.val res.1 * Coeff.val qt + Coeff.val res.2 ∧
    (Coeff.val res.2).degree < (Coeff.val qt).degree := by
  induction fuel generalizing acc p with
  | zero =>
    have hpt : coeffTrim p = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf)
    have hp0 : Coeff.val p = 0 := (coeffTrim_eq_nil_iff p).mp hpt
    refine ⟨by simp [coeffDivModAux, coeffTrim_val, hpt, hp0, Coeff.val_nil], ?_⟩
    simp only [coeffDivModAux, hpt, Coeff.val_nil, Polynomial.degree_zero]
    rw [Polynomial.degree_eq_natDegree hqne]
    exact WithBot.bot_lt_coe _
  | succ fuel ih =>
    simp only [coeffDivModAux]
    have hq_len : qt.length = (Coeff.val qt).natDegree + 1 := by
      have := coeffTrim_length_eq_natDegree_succ hqne
      rwa [coeffTrim_of_isTrimmed hq] at this
    by_cases hlt : (coeffTrim p).length < qt.length
    · simp only [hlt, ↓reduceIte, coeffTrim_val]
      refine ⟨by trivial, ?_⟩
      by_cases hp0 : Coeff.val p = 0
      · rw [hp0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hqne]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hqne]
        have hp_len := coeffTrim_length_eq_natDegree_succ hp0
        exact_mod_cast (by omega : (Coeff.val p).natDegree < (Coeff.val qt).natDegree)
    · simp only [hlt, ↓reduceIte]
      set pt := coeffTrim p
      have hpt_ne_list : pt ≠ [] := by intro h; rw [h] at hlt; exact hlt (by simp; omega)
      have hpt_ne : Coeff.val pt ≠ 0 := by
        intro hz
        have := (coeffTrim_eq_nil_iff pt).mpr hz
        rw [coeffTrim_idem] at this
        exact hpt_ne_list this
      have hp_len : pt.length = (Coeff.val pt).natDegree + 1 := by
        have := coeffTrim_length_eq_natDegree_succ hpt_ne
        rwa [coeffTrim_idem] at this
      set shift := pt.length - qt.length
      set c := ratMul (coeffLead pt) lqInv
      set term := coeffShift shift [c]
      set p' := coeffSub pt (coeffShift shift (coeffScale c qt))
      have hp'_val : Coeff.val p' = Coeff.val pt - Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt := by
        simp [p', coeffSub_val, coeffShift_val, coeffScale_val]; ring
      have hterm_val : Coeff.val term = Polynomial.C (RatCode.val c) * Polynomial.X ^ shift := by
        simp [term, coeffShift_val, Coeff.val_cons, Coeff.val_nil]
      have hlead_pt : RatCode.val (coeffLead pt) = (Coeff.val pt).leadingCoeff :=
        coeffLead_val_of_isTrimmed (isTrimmed_coeffTrim p) hpt_ne_list
      have hc_val : RatCode.val c = (Coeff.val pt).leadingCoeff * (Coeff.val qt).leadingCoeff⁻¹ := by
        simp [c, ratMul_val, hlq, hlead_pt]
      have hp'_deg : (coeffTrim p').length < pt.length := by
        by_cases hp'0 : Coeff.val p' = 0
        · rw [(coeffTrim_eq_nil_iff p').mpr hp'0]; simp; omega
        · rw [coeffTrim_length_eq_natDegree_succ hp'0, hp_len]
          suffices (Coeff.val p').natDegree < (Coeff.val pt).natDegree by omega
          have hqlead : (Coeff.val qt).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
          have hplead : (Coeff.val pt).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpt_ne
          have hcne : RatCode.val c ≠ 0 := by rw [hc_val]; exact mul_ne_zero hplead (inv_ne_zero hqlead)
          have hsub_ne : Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt ≠ 0 :=
            mul_ne_zero (mul_ne_zero (Polynomial.C_ne_zero.mpr hcne) (pow_ne_zero _ Polynomial.X_ne_zero)) hqne
          have hsub_deg : (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).natDegree = (Coeff.val pt).natDegree := by
            rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hcne) (pow_ne_zero _ Polynomial.X_ne_zero)) hqne,
              Polynomial.natDegree_C_mul hcne, Polynomial.natDegree_X_pow]
            omega
          have hsub_lead : (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).leadingCoeff = (Coeff.val pt).leadingCoeff := by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              Polynomial.leadingCoeff_X_pow, mul_one, hc_val, mul_assoc, inv_mul_cancel₀ hqlead, mul_one]
          have hdeg_le : (Coeff.val p').degree ≤ (Coeff.val pt).degree := by
            rw [hp'_val]
            calc (Coeff.val pt - Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).degree
                ≤ max (Coeff.val pt).degree (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).degree :=
                  Polynomial.degree_sub_le _ _
              _ = (Coeff.val pt).degree := by
                  rw [Polynomial.degree_eq_natDegree hpt_ne, Polynomial.degree_eq_natDegree hsub_ne,
                    hsub_deg, max_self]
          have hcoeff_zero : (Coeff.val p').coeff (Coeff.val pt).natDegree = 0 := by
            rw [hp'_val, Polynomial.coeff_sub]
            have h1 : (Coeff.val pt).coeff (Coeff.val pt).natDegree = (Coeff.val pt).leadingCoeff := rfl
            have h2 : (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).coeff (Coeff.val pt).natDegree =
                (Polynomial.C (RatCode.val c) * Polynomial.X ^ shift * Coeff.val qt).leadingCoeff := by
              rw [← hsub_deg]; rfl
            rw [h1, h2, hsub_lead, sub_self]
          have hlt_deg : (Coeff.val p').degree < (Coeff.val pt).degree := by
            refine lt_of_le_of_ne hdeg_le fun heq => ?_
            have hle_lead : (Coeff.val p').leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp'0
            have hnd : (Coeff.val p').natDegree = (Coeff.val pt).natDegree :=
              Polynomial.natDegree_eq_of_degree_eq heq
            rw [Polynomial.leadingCoeff, hnd, hcoeff_zero] at hle_lead
            exact hle_lead rfl
          rw [Polynomial.degree_eq_natDegree hp'0, Polynomial.degree_eq_natDegree hpt_ne] at hlt_deg
          exact_mod_cast hlt_deg
      obtain ⟨heq, hdeg⟩ := ih (coeffAdd acc term) p' (by omega)
      refine ⟨?_, hdeg⟩
      rw [← heq, coeffAdd_val, hterm_val, hp'_val, ← coeffTrim_val p]
      ring

theorem coeffDivMod_spec {p q : Coeff} (hqne : Coeff.val q ≠ 0) :
    Coeff.val p = Coeff.val (coeffDivMod p q).1 * Coeff.val q + Coeff.val (coeffDivMod p q).2 ∧
    (Coeff.val (coeffDivMod p q).2).degree < (Coeff.val q).degree := by
  unfold coeffDivMod
  have hqt_ne : Coeff.val (coeffTrim q) ≠ 0 := by rwa [coeffTrim_val]
  have hqt_nonempty : (coeffTrim q).isEmpty = false := by
    cases h : (coeffTrim q).isEmpty
    · rfl
    · exfalso; exact hqt_ne (by rw [List.isEmpty_iff.mp h, Coeff.val_nil])
  have hqt_list : coeffTrim q ≠ [] := fun h => hqt_ne (by rw [h, Coeff.val_nil])
  have hlq : RatCode.val (ratInv (coeffLead (coeffTrim q))) = (Coeff.val (coeffTrim q)).leadingCoeff⁻¹ := by
    rw [ratInv_val, coeffLead_val_of_isTrimmed (isTrimmed_coeffTrim q) hqt_list]
  simp only [hqt_nonempty, Bool.false_eq_true, ↓reduceIte]
  have hspec := coeffDivModAux_spec (coeffTrim q) (isTrimmed_coeffTrim q) hqt_ne _ hlq
    (coeffTrim p).length [] (coeffTrim p) (by rw [coeffTrim_idem])
  simpa [Coeff.val_nil, coeffTrim_val] using hspec

private theorem coeffExtGcdAux_spec (a b : Coeff) (fuel : ℕ)
    (old_r old_s old_t r s t : Coeff)
    (h1 : Coeff.val old_s * Coeff.val a + Coeff.val old_t * Coeff.val b = Coeff.val old_r)
    (h2 : Coeff.val s * Coeff.val a + Coeff.val t * Coeff.val b = Coeff.val r)
    (hf : (coeffTrim r).length ≤ fuel) :
    let res := coeffExtGcdAux fuel a b (old_r, old_s, old_t) (r, s, t)
    Coeff.val res.2.1 * Coeff.val a + Coeff.val res.2.2 * Coeff.val b = Coeff.val res.1 ∧
    Coeff.val res.1 ∣ Coeff.val old_r ∧ Coeff.val res.1 ∣ Coeff.val r := by
  induction fuel generalizing old_r old_s old_t r s t with
  | zero =>
    have hr0 : Coeff.val r = 0 := (coeffTrim_eq_nil_iff r).mp (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hf))
    exact ⟨h1, dvd_refl _, by rw [hr0]; exact dvd_zero _⟩
  | succ fuel ih =>
    simp only [coeffExtGcdAux]
    by_cases hrz : coeffIsZero r = true
    · simp only [hrz, ↓reduceIte]
      have hr0 : Coeff.val r = 0 := (coeffIsZero_iff r).mp hrz
      exact ⟨h1, dvd_refl _, by rw [hr0]; exact dvd_zero _⟩
    · simp only [hrz, Bool.false_eq_true, ↓reduceIte]
      have hrne : Coeff.val r ≠ 0 := fun h => hrz ((coeffIsZero_iff r).mpr h)
      obtain ⟨hdiv, hdeg⟩ := coeffDivMod_spec (p := old_r) hrne
      set qr := coeffDivMod old_r r
      have hlen_lt : (coeffTrim qr.2).length < (coeffTrim r).length := by
        by_cases h0 : Coeff.val qr.2 = 0
        · rw [(coeffTrim_eq_nil_iff qr.2).mpr h0]
          have : coeffTrim r ≠ [] := fun h => hrne ((coeffTrim_eq_nil_iff r).mp h)
          exact List.length_pos_of_ne_nil this
        · rw [coeffTrim_length_eq_natDegree_succ h0, coeffTrim_length_eq_natDegree_succ hrne]
          rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hrne] at hdeg
          have : (Coeff.val qr.2).natDegree < (Coeff.val r).natDegree := by exact_mod_cast hdeg
          omega
      have hnext : Coeff.val (coeffSub old_s (coeffMul qr.1 s)) * Coeff.val a +
          Coeff.val (coeffSub old_t (coeffMul qr.1 t)) * Coeff.val b = Coeff.val qr.2 := by
        rw [coeffSub_val, coeffSub_val, coeffMul_val, coeffMul_val]
        linear_combination h1 - Coeff.val qr.1 * h2 + hdiv
      obtain ⟨hbez, hd_r, hd_rem⟩ := ih r s t qr.2 _ _ h2 hnext (by omega)
      refine ⟨hbez, ?_, hd_r⟩
      rw [hdiv]
      exact dvd_add (dvd_mul_of_dvd_right hd_r _) hd_rem

/-- Exact soundness of `coeffInv`: for irreducible `q` representing `α`, any `a` with `a(α) ≠ 0`
satisfies `a(α) * (coeffInv q a)(α) = 1`. -/
theorem coeffInv_eval_mul {q a : Coeff} {α : K} (hq : q.Represents α)
    (ha : Coeff.eval a α ≠ 0) :
    Coeff.eval a α * Coeff.eval (coeffInv q a) α = 1 := by
  have hqne : Coeff.val q ≠ 0 := by
    rw [hq.1]; exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := ℚ) α)
  have hbt_len : (coeffTrim (coeffTrim q)).length ≤ (coeffTrim q).length + 1 := by
    rw [coeffTrim_idem]; omega
  have h1 : Coeff.val [(1, 1)] * Coeff.val (coeffTrim a) + Coeff.val ([] : Coeff) * Coeff.val (coeffTrim q) =
      Coeff.val (coeffTrim a) := by
    simp [Coeff.val_cons, Coeff.val_nil, RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  have h2 : Coeff.val ([] : Coeff) * Coeff.val (coeffTrim a) + Coeff.val [(1, 1)] * Coeff.val (coeffTrim q) =
      Coeff.val (coeffTrim q) := by
    simp [Coeff.val_cons, Coeff.val_nil, RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  obtain ⟨hbez, hd_a, hd_q⟩ := coeffExtGcdAux_spec (coeffTrim a) (coeffTrim q)
    ((coeffTrim q).length + 1) (coeffTrim a) [(1, 1)] [] (coeffTrim q) [] [(1, 1)] h1 h2 hbt_len
  set res := coeffExtGcdAux ((coeffTrim q).length + 1) (coeffTrim a) (coeffTrim q)
    (coeffTrim a, [(1, 1)], []) (coeffTrim q, [], [(1, 1)])
  rw [coeffTrim_val (p := q)] at hd_q
  rw [coeffTrim_val (p := a)] at hd_a
  rw [coeffTrim_val (p := a), coeffTrim_val (p := q)] at hbez
  have hg_ne : Coeff.val res.1 ≠ 0 := by
    intro h0; rw [h0] at hd_q; exact hqne (zero_dvd_iff.mp hd_q)
  have hg_unit : IsUnit (Coeff.val res.1) := by
    have hirr : Irreducible (Coeff.val q) := by
      rw [hq.1]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := ℚ) α)
    obtain ⟨k, hk⟩ := hd_q
    rcases hirr.isUnit_or_isUnit hk with hu | hu
    · exact hu
    · exfalso
      have hqd : Coeff.val q ∣ Coeff.val res.1 := ⟨(hu.unit⁻¹ : (Polynomial ℚ)ˣ), by
        have hk' : Coeff.val res.1 * ↑hu.unit = Coeff.val q := by
          calc Coeff.val res.1 * ↑hu.unit = Coeff.val res.1 * k := by rw [hu.unit_spec]
            _ = Coeff.val q := hk.symm
        rw [← hk', mul_assoc, Units.mul_inv, mul_one]⟩
      have hqa : Coeff.val q ∣ Coeff.val a := dvd_trans hqd hd_a
      rw [hq.1, minpoly.dvd_iff] at hqa
      exact ha (by rwa [Coeff.eval_eq])
  have hgt_nonempty : (coeffTrim res.1).isEmpty = false := by
    cases h : (coeffTrim res.1).isEmpty
    · rfl
    · exfalso; exact hg_ne (by rw [← coeffTrim_val res.1, List.isEmpty_iff.mp h, Coeff.val_nil])
  have hlead_ne : (Coeff.val res.1).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hg_const : Coeff.val res.1 = Polynomial.C (Coeff.val res.1).leadingCoeff := by
    have hdeg0 : (Coeff.val res.1).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hg_unit
    rw [Polynomial.leadingCoeff, hdeg0]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hlead_eq : RatCode.val (coeffLead (coeffTrim res.1)) = (Coeff.val res.1).leadingCoeff := by
    have hlist : coeffTrim res.1 ≠ [] := fun h => hg_ne (by rw [← coeffTrim_val res.1, h, Coeff.val_nil])
    rw [coeffLead_val_of_isTrimmed (isTrimmed_coeffTrim res.1) hlist, coeffTrim_val]
  have hbez_eval : Coeff.eval res.2.1 α * Coeff.eval a α = Polynomial.aeval α (Coeff.val res.1) := by
    have := congrArg (Polynomial.aeval α) hbez
    rw [map_add, map_mul, map_mul, hq.1, minpoly.aeval, mul_zero, add_zero] at this
    simpa [Coeff.eval_eq] using this
  have hinv_eq : Coeff.eval (coeffInv q a) α =
      (Coeff.val res.1).leadingCoeff⁻¹ • Coeff.eval res.2.1 α := by
    unfold coeffInv coeffExtGcd
    rw [coeffMod_eval_eq hq]
    dsimp only []
    change Coeff.eval (if (coeffTrim res.1).isEmpty = true then ([], [], [])
      else (coeffScale (ratInv (coeffLead (coeffTrim res.1))) (coeffTrim res.1),
            coeffScale (ratInv (coeffLead (coeffTrim res.1))) res.2.1,
            coeffScale (ratInv (coeffLead (coeffTrim res.1))) res.2.2)).2.1 α = _
    rw [ite_eq_right (by simp [hgt_nonempty])]
    simp only [Coeff.eval_eq, coeffScale_val, map_mul, Polynomial.aeval_C, ratInv_val, hlead_eq]
    rw [Algebra.smul_def]
  rw [hinv_eq, mul_comm, Algebra.smul_mul_assoc, hbez_eval, hg_const, Polynomial.aeval_C,
    Algebra.smul_def, ← map_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlead_ne, map_one]

end ExtraSoundness

/-! ## Computability via `OAI`'s `eff` tactic -/

section Computability

open OAI.NumberTheory.Transcendence.Effective

set_option synthInstance.maxSize 1000

@[local effect] theorem eff_normRat : Eff normRat := by unfold normRat; eff
@[local effect] theorem eff_ratIsZero : Eff ratIsZero := by unfold ratIsZero; eff
@[local effect] theorem eff_ratAdd : Eff ratAdd := by unfold ratAdd; eff
@[local effect] theorem eff_ratNeg : Eff ratNeg := by unfold ratNeg; eff
@[local effect] theorem eff_ratSub : Eff ratSub := by unfold ratSub; eff
@[local effect] theorem eff_ratMul : Eff ratMul := by unfold ratMul; eff
@[local effect] theorem eff_ratInv : Eff ratInv := by unfold ratInv; eff

@[local effect] theorem eff_coeffTrimStep : Eff coeffTrimStep := by
  eff_intro r ts
  unfold coeffTrimStep
  eff_destruct! ts with [] [t ts'] <;> eff

@[local effect] theorem eff_coeffTrim : Eff coeffTrim := by unfold coeffTrim; eff
@[local effect] theorem eff_coeffIsZero : Eff coeffIsZero := by unfold coeffIsZero; eff

@[local effect] theorem eff_coeffAdd : Eff coeffAdd := by
  eff_list_induction a p' ih
  · eff_intro q; rw [coeffAdd]; eff
  · eff_intro q
    eff_destruct! q with [] [b q']
    · simp only [coeffAdd]; eff
    · simp only [coeffAdd]; eff

@[local effect] theorem eff_coeffNeg : Eff coeffNeg := by unfold coeffNeg; eff
@[local effect] theorem eff_coeffSub : Eff coeffSub := by unfold coeffSub; eff
@[local effect] theorem eff_coeffScale : Eff coeffScale := by unfold coeffScale; eff
@[local effect] theorem eff_coeffShift : Eff coeffShift := by unfold coeffShift; eff

@[local effect] theorem eff_coeffMul : Eff coeffMul := by
  eff_list_induction a p' ih
  · eff_intro q; rw [coeffMul]; eff
  · eff_intro q; rw [coeffMul]; eff

@[local effect] theorem eff_coeffPow : Eff coeffPow := by
  eff_intro p
  eff_apply can_nat_induction (fun n => getE (coeffPow p n))
  · rw [coeffPow]; eff
  · eff_intro n _; rw [coeffPow]; eff

@[local effect] theorem eff_coeffLead : Eff coeffLead := by
  eff_list_induction a rs ih
  · rw [coeffLead]; eff
  · eff_destruct! rs with [] [b bs]
    · simp only [coeffLead]; eff
    · simp only [coeffLead]; eff

@[local effect] theorem eff_coeffModAux : Eff coeffModAux := by
  eff_intro qt lqInv
  eff_apply can_nat_induction (fun fuel => getE (coeffModAux qt lqInv fuel))
  · eff_intro p; rw [coeffModAux]; eff
  · eff_intro f _ p
    simp only [coeffModAux]
    eff_cases hlt : (coeffTrim p).length < qt.length
    · eff
    · rw [ite_eq_left hlt]; eff
    · rw [ite_eq_right hlt]; eff

@[local effect] theorem eff_coeffMod : Eff coeffMod := by unfold coeffMod; eff

@[local effect] theorem eff_insertNat : Eff insertNat := by
  eff_intro x
  eff_list_induction y ys ih
  · rw [insertNat]; eff
  · simp only [insertNat]
    eff_cases hle : x ≤ y
    · eff
    · rw [ite_eq_left hle]; eff
    · rw [ite_eq_right hle]; eff

@[local effect] theorem eff_sortMon : Eff sortMon := by
  eff_list_induction x xs ih
  · rw [sortMon]; eff
  · rw [sortMon]; eff

@[local effect] theorem eff_lexLt : Eff lexLt := by
  eff_list_induction x xs ih
  · eff_intro b
    eff_destruct! b with [] [y ys] <;> simp only [lexLt] <;> eff
  · eff_intro b
    eff_destruct! b with [] [y ys]
    · simp only [lexLt]; eff
    · simp only [lexLt]
      eff_cases h1 : x < y
      · eff
      · rw [ite_eq_left h1]; eff
      · rw [ite_eq_right h1]
        eff_cases h2 : y < x
        · eff
        · rw [ite_eq_left h2]; eff
        · rw [ite_eq_right h2]; eff

@[local effect] theorem eff_insertTerm : Eff insertTerm := by
  eff_intro m c
  eff_list_induction z rest ih
  · rw [insertTerm]; eff
  · simp only [insertTerm]
    eff_cases h1 : (m == z.1) = true
    · eff
    · rw [ite_eq_left h1]; eff
    · rw [ite_eq_right h1]
      eff_cases h2 : lexLt m z.1 = true
      · eff
      · rw [ite_eq_left h2]; eff
      · rw [ite_eq_right h2]; eff

@[local effect] theorem eff_polyNorm : Eff polyNorm := by unfold polyNorm; eff
@[local effect] theorem eff_polyNormalEq : Eff polyNormalEq := by unfold polyNormalEq; eff
@[local effect] theorem eff_polyAdd : Eff polyAdd := by unfold polyAdd; eff
@[local effect] theorem eff_polyNeg : Eff polyNeg := by unfold polyNeg; eff
@[local effect] theorem eff_polySub : Eff polySub := by unfold polySub; eff
@[local effect] theorem eff_polyMulRaw : Eff polyMulRaw := by unfold polyMulRaw; eff
@[local effect] theorem eff_polyMul : Eff polyMul := by unfold polyMul; eff
@[local effect] theorem eff_polyConst : Eff polyConst := by unfold polyConst; eff
@[local effect] theorem eff_polyOne : Eff polyOne := by unfold polyOne; eff

@[local effect] theorem eff_monDeriv : Eff monDeriv := by
  eff_intro k
  eff_list_induction i is ih
  · rw [monDeriv]; eff
  · simp only [monDeriv]
    eff_cases h1 : (i == k) = true
    · eff
    · rw [ite_eq_left h1]; eff
    · rw [ite_eq_right h1]; eff

@[local effect] theorem eff_polyPartialDeriv : Eff polyPartialDeriv := by unfold polyPartialDeriv; eff
@[local effect] theorem eff_polyDehomogenize : Eff polyDehomogenize := by unfold polyDehomogenize; eff
@[local effect] theorem eff_coeffSubst : Eff coeffSubst := by unfold coeffSubst; eff
@[local effect] theorem eff_baseChangeCurve : Eff baseChangeCurve := by unfold baseChangeCurve; eff
@[local effect] theorem eff_evalUnivarMod : Eff evalUnivarMod := by unfold evalUnivarMod; eff

@[local effect] theorem eff_homogMonomialLists : Eff homogMonomialLists := by
  eff_apply can_nat_induction (fun n => getE (homogMonomialLists n))
  · eff_intro d
    eff_destruct! d with [] [d'] <;> simp only [homogMonomialLists] <;> eff
  · eff_intro n _
    eff_apply can_nat_induction (fun d => getE (homogMonomialLists (n + 1) d))
    · simp only [homogMonomialLists]; eff
    · eff_intro d _
      simp only [homogMonomialLists]
      eff_apply can_list_append
      · eff
      · eff

@[local effect] theorem eff_homogMonomials : Eff homogMonomials := by unfold homogMonomials; eff
@[local effect] theorem eff_polyEvalAtPoint : Eff polyEvalAtPoint := by unfold polyEvalAtPoint; eff
@[local effect] theorem eff_polyScaledEq : Eff polyScaledEq := by unfold polyScaledEq; eff

@[local effect] theorem eff_coeffDivModAux : Eff coeffDivModAux := by
  eff_intro qt lqInv
  eff_apply can_nat_induction (fun fuel => getE (coeffDivModAux qt lqInv fuel))
  · eff_intro acc p; rw [coeffDivModAux]; eff
  · eff_intro f _ acc p
    simp only [coeffDivModAux]
    eff_cases hlt : (coeffTrim p).length < qt.length
    · eff
    · rw [ite_eq_left hlt]; eff
    · rw [ite_eq_right hlt]; eff

@[local effect] theorem eff_coeffDivMod : Eff coeffDivMod := by unfold coeffDivMod; eff

@[local effect] theorem eff_coeffExtGcdAux : Eff coeffExtGcdAux := by
  eff_apply can_nat_induction (fun fuel => getE (coeffExtGcdAux fuel))
  · eff_intro a b old cur; rw [coeffExtGcdAux]; eff
  · eff_intro f _ a b old cur
    eff_destruct! old with [old_r old_st]
    eff_destruct! old_st with [old_s old_t]
    eff_destruct! cur with [r st]
    eff_destruct! st with [s t]
    simp only [coeffExtGcdAux]
    eff_cases hrz : coeffIsZero r = true
    · eff
    · rw [ite_eq_left hrz]; eff
    · rw [ite_eq_right hrz]; eff

@[local effect] theorem eff_coeffExtGcd : Eff coeffExtGcd := by unfold coeffExtGcd; eff
@[local effect] theorem eff_coeffInv : Eff coeffInv := by unfold coeffInv; eff

public theorem computable_normRat : Computable normRat := eff_iff_computable.mp eff_normRat
public theorem computable_ratAdd : Computable₂ ratAdd := eff_iff_computable.mp (by eff)
public theorem computable_ratSub : Computable₂ ratSub := eff_iff_computable.mp (by eff)
public theorem computable_ratMul : Computable₂ ratMul := eff_iff_computable.mp (by eff)
public theorem computable_ratNeg : Computable ratNeg := eff_iff_computable.mp eff_ratNeg
public theorem computable_ratInv : Computable ratInv := eff_iff_computable.mp eff_ratInv
public theorem computable_ratIsZero : Computable ratIsZero := eff_iff_computable.mp eff_ratIsZero
public theorem computable_coeffTrim : Computable coeffTrim := eff_iff_computable.mp eff_coeffTrim
public theorem computable_coeffIsZero : Computable coeffIsZero := eff_iff_computable.mp eff_coeffIsZero
public theorem computable_coeffAdd : Computable₂ coeffAdd := eff_iff_computable.mp (by eff)
public theorem computable_coeffNeg : Computable coeffNeg := eff_iff_computable.mp eff_coeffNeg
public theorem computable_coeffSub : Computable₂ coeffSub := eff_iff_computable.mp (by eff)
public theorem computable_coeffScale : Computable₂ coeffScale := eff_iff_computable.mp (by eff)
public theorem computable_coeffMul : Computable₂ coeffMul := eff_iff_computable.mp (by eff)
public theorem computable_coeffPow : Computable₂ coeffPow := eff_iff_computable.mp (by eff)
public theorem computable_coeffMod : Computable₂ coeffMod := eff_iff_computable.mp (by eff)
public theorem computable_coeffInv : Computable₂ coeffInv := eff_iff_computable.mp (by eff)
public theorem computable_polyNorm : Computable (fun x : (Coeff × ℕ) × Poly => polyNorm x.1.1 x.1.2 x.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyNormalEq :
    Computable (fun x : (Coeff × ℕ) × (Poly × Poly) => polyNormalEq x.1.1 x.1.2 x.2.1 x.2.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyAdd :
    Computable (fun x : (Coeff × ℕ) × (Poly × Poly) => polyAdd x.1.1 x.1.2 x.2.1 x.2.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_polySub :
    Computable (fun x : (Coeff × ℕ) × (Poly × Poly) => polySub x.1.1 x.1.2 x.2.1 x.2.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyMul :
    Computable (fun x : (Coeff × ℕ) × (Poly × Poly) => polyMul x.1.1 x.1.2 x.2.1 x.2.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyPartialDeriv : Computable₂ polyPartialDeriv :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyDehomogenize : Computable₂ polyDehomogenize :=
  eff_iff_computable.mp (by eff)
public theorem computable_coeffSubst :
    Computable (fun x : (Coeff × Coeff) × Coeff => coeffSubst x.1.1 x.1.2 x.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_baseChangeCurve :
    Computable (fun x : (Coeff × Coeff) × List Poly => baseChangeCurve x.1.1 x.1.2 x.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_evalUnivarMod :
    Computable (fun x : (Coeff × List Coeff) × Coeff => evalUnivarMod x.1.1 x.1.2 x.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_homogMonomials : Computable₂ homogMonomials :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyEvalAtPoint :
    Computable (fun x : (Coeff × Poly) × List Coeff => polyEvalAtPoint x.1.1 x.1.2 x.2) :=
  eff_iff_computable.mp (by eff)
public theorem computable_polyScaledEq :
    Computable (fun x : (Coeff × List Coeff) × List Coeff => polyScaledEq x.1.1 x.1.2 x.2) :=
  eff_iff_computable.mp (by eff)

end Computability

end JSP1049
