import JSP1049.NullstellensatzElim
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-!
# Computable Root Enumeration and Projective Height Bounds (`JSP-001049`)

Given `CurveInput`, `CanonCert`, and `ElimCert`, this module:
1. Enumerates all `L`-roots of any nonzero univariate polynomial `g : Coeff` using
   `traceGram_adjugate_integral` and `coeffBoxBound` (`univarRootsInL`).
2. Collects candidate coordinates on each chart `i < n`, filters Cartesian products against
   `baseChangeCurve emb_KL q_L Fs`, and deduplicates up to `Lˣ`-scaling (`enumeratePoints`).
3. Computes an explicit natural-number upper bound `maxPointHeightBound q_L pts` on the
   `projectiveHeight` of all `L`-rational points in `X(L)`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.EffectiveVojta

namespace JSP1049

set_option synthInstance.maxSize 4096

/-! ## 1. Computable enumeration of `L`-roots of a nonzero univariate polynomial -/

/-- Integer box `[-M, M]`. -/
def intBox (M : ℕ) : List ℤ :=
  (List.range (2 * M + 1)).map fun k : ℕ => (k : ℤ) - (M : ℤ)

theorem mem_intBox_iff {M : ℕ} {z : ℤ} : z ∈ intBox M ↔ z.natAbs ≤ M := by
  unfold intBox
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : (k : ℤ) < 2 * (M : ℤ) + 1 := by exact_mod_cast hk
    omega
  · intro hz
    have h1 : z ≤ (M : ℤ) := le_trans Int.le_natAbs (Int.ofNat_le.mpr hz)
    have h2 : -(M : ℤ) ≤ z := by
      have : -z ≤ ((-z).natAbs : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at this
      linarith [Int.ofNat_le.mpr hz]
    refine ⟨(z + (M : ℤ)).toNat, by omega, by omega⟩

/-- Cartesian product of a list of lists. -/
def listProd {α : Type} (xss : List (List α)) : List (List α) :=
  xss.reverse.foldl (fun acc xs => xs.flatMap fun x => acc.map (x :: ·)) [[]]

theorem mem_listProd_iff {α : Type} {xss : List (List α)} {ys : List α} :
    ys ∈ listProd xss ↔ List.Forall₂ (· ∈ ·) ys xss := by
  have hfold : ∀ (l : List (List α)) (acc : List (List α)) (zs : List α),
      zs ∈ l.foldl (fun a xs => xs.flatMap fun x => a.map (x :: ·)) acc ↔
        ∃ p s, zs = p ++ s ∧ List.Forall₂ (· ∈ ·) p l.reverse ∧ s ∈ acc := by
    intro l
    induction l with
    | nil =>
      intro acc zs
      simp [List.reverse_nil]
    | cons hd tl ih =>
      intro acc zs
      rw [List.foldl_cons, ih]
      simp only [List.reverse_cons, List.mem_flatMap, List.mem_map]
      have hfa : ∀ {a b : List α} {x y : List (List α)},
          List.Forall₂ (· ∈ ·) a x → List.Forall₂ (· ∈ ·) b y →
            List.Forall₂ (· ∈ ·) (a ++ b) (x ++ y) := by
        intro a b x y ha hb
        induction ha with
        | nil => simpa using hb
        | cons h1 _ ih1 => exact List.Forall₂.cons h1 ih1
      constructor
      · rintro ⟨p, s, rfl, hp, x, hx, s', hs', rfl⟩
        refine ⟨p ++ [x], s', by simp [List.append_assoc], ?_, hs'⟩
        exact hfa hp (List.Forall₂.cons hx List.Forall₂.nil)
      · rintro ⟨p, s', rfl, hp, hs'⟩
        have hlen : p.length = tl.reverse.length + 1 := by
          simpa using hp.length_eq
        obtain ⟨p', x, rfl⟩ : ∃ p' x, p = p' ++ [x] := by
          cases hrev : p.reverse with
          | nil =>
            have : p.length = 0 := by simpa using congrArg List.length hrev
            omega
          | cons x r =>
            exact ⟨r.reverse, x, by simpa using congrArg List.reverse hrev⟩
        have hfa_snoc : ∀ {a : List α} {x : α} {l : List (List α)} {xs : List α},
            List.Forall₂ (· ∈ ·) (a ++ [x]) (l ++ [xs]) →
              List.Forall₂ (· ∈ ·) a l ∧ x ∈ xs := by
          intro a x l xs h
          induction a generalizing l with
          | nil =>
            cases l with
            | nil => simpa using h
            | cons _ _ =>
              cases h with
              | cons _ h' =>
                have hlen := h'.length_eq
                simp at hlen
          | cons _ _ ih =>
            cases l with
            | nil =>
              cases h with
              | cons _ h' => exact absurd h'.length_eq (by simp)
            | cons _ _ =>
              cases h with
              | cons ha h' =>
                obtain ⟨h1, h2⟩ := ih h'
                exact ⟨List.Forall₂.cons ha h1, h2⟩
        obtain ⟨hp', hx⟩ := hfa_snoc hp
        exact ⟨p', x :: s', by simp [List.append_assoc], hp', x, hx, s', hs', rfl⟩
  unfold listProd
  rw [hfold]
  simp only [List.reverse_reverse, List.mem_singleton]
  constructor
  · rintro ⟨p, s, rfl, hp, rfl⟩; simpa using hp
  · intro h; exact ⟨ys, [], by simp, h, rfl⟩

/-- Convert `(ns : List ℤ)` and denominator `D : ℤ` (`D ≠ 0`) into a `Coeff` representing
`(∑ j, ns[j] * (coeffDenom q_L * β)^j) / D`. -/
def nsToCoeff (q_L : Coeff) (D : ℤ) (ns : List ℤ) : Coeff :=
  let c := coeffDenom q_L
  let sgn : ℤ := if D < 0 then -1 else 1
  let dAbs : ℕ := max 1 D.natAbs
  (ns.zipIdx 0).map fun p => (sgn * p.1 * (c : ℤ) ^ p.2, dAbs)

theorem nsToCoeff_eval {L : Type} [Field L] [CharZero L] (q_L : Coeff) {D : ℤ} (hD : D ≠ 0)
    (ns : List ℤ) (β : L) :
    Coeff.eval (nsToCoeff q_L D ns) β =
      (∑ j : Fin ns.length, (ns[j] : L) * ((coeffDenom q_L : L) * β) ^ j.val) / (D : L) := by
  have haux : ∀ (xs : List ℤ) (offset : ℕ),
      Coeff.eval ((xs.zipIdx offset).map fun p =>
        ((if D < 0 then (-1 : ℤ) else 1) * p.1 * (coeffDenom q_L : ℤ) ^ p.2, max 1 D.natAbs)) β =
      (∑ j : Fin xs.length, (xs[j] : L) * (coeffDenom q_L : L) ^ (j.val + offset) * β ^ j.val) / (D : L) := by
    intro xs
    induction xs with
    | nil =>
      intro offset
      simp [Coeff.eval_nil]
    | cons x xs ih =>
      intro offset
      rw [List.zipIdx_cons, List.map_cons, Coeff.eval_cons, ih (offset + 1)]
      dsimp only
      have hmax : max 1 D.natAbs = D.natAbs := max_eq_right (Int.natAbs_pos.mpr hD)
      have hratL : (((if D < 0 then (-1 : ℤ) else 1) * x * (coeffDenom q_L : ℤ) ^ offset : ℤ) : L) /
          ((max 1 D.natAbs : ℕ) : L) =
          ((x : L) * (coeffDenom q_L : L) ^ offset) / (D : L) := by
        rw [hmax]
        have hD_L : (D : L) ≠ 0 := Int.cast_ne_zero.mpr hD
        split_ifs with hneg
        · have hDn_z : (D.natAbs : ℤ) = -D := Int.ofNat_natAbs_of_nonpos hneg.le
          have hDn : (D.natAbs : L) = -(D : L) := by
            rw [← Int.cast_natCast D.natAbs, hDn_z, Int.cast_neg]
          rw [hDn]; push_cast; field_simp [hD_L]
        · have hDp_z : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg (not_lt.mp hneg)
          have hDp : (D.natAbs : L) = (D : L) := by
            rw [← Int.cast_natCast D.natAbs, hDp_z]
          rw [hDp]; push_cast; field_simp [hD_L]
      rw [hratL]
      dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add, Fin.val_succ, pow_zero, mul_one]
      have hsum : (∑ j : Fin xs.length, (xs[j] : L) * (coeffDenom q_L : L) ^ (j.val + (offset + 1)) * β ^ j.val) =
          (coeffDenom q_L : L) *
            ∑ j : Fin xs.length, (xs[j] : L) * (coeffDenom q_L : L) ^ (j.val + offset) * β ^ j.val := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [show j.val + (offset + 1) = (j.val + offset) + 1 from by omega, pow_succ']
        ring
      rw [hsum]
      have hD_L : (D : L) ≠ 0 := Int.cast_ne_zero.mpr hD
      field_simp [hD_L]
      rw [Finset.mul_sum]
      congr 1
      · simp [mul_comm]
      · apply Finset.sum_congr rfl; intro j _
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
        rw [show j.val + 1 + offset = (j.val + offset) + 1 from by omega, pow_succ', pow_succ']
        ring
  have h0 := haux ns 0
  simp only [nsToCoeff]
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [add_zero, mul_pow]
  ring

/-- Leading integer numerator of `coeffDenom (coeffTrim g) * coeffLead (coeffTrim g)`. -/
def leadInt (g : Coeff) : ℤ :=
  let gt := coeffTrim g
  let r := coeffLead gt
  let D := coeffDenom gt
  let d := max 1 r.2
  r.1 * ((D / d : ℕ) : ℤ)

private theorem coeffLead_mem : ∀ {p : Coeff}, p ≠ [] → coeffLead p ∈ p
  | [], h => absurd rfl h
  | [a], _ => by simp [coeffLead]
  | _ :: b :: bs, _ => List.mem_cons_of_mem _ (coeffLead_mem (List.cons_ne_nil b bs))

private theorem coeffLead_val_eq_leadingCoeff {g : Coeff} (hg : coeffIsZero g = false) :
    RatCode.val (coeffLead (coeffTrim g)) = (Coeff.val (coeffTrim g)).leadingCoeff := by
  have htrim_ne : coeffTrim g ≠ [] := by
    intro h; simp [coeffIsZero, h] at hg
  have haux : ∀ p : Coeff, coeffTrim p = p → p ≠ [] →
      RatCode.val (coeffLead p) = (Coeff.val p).leadingCoeff := by
    intro p
    induction p with
    | nil => intro _ h; exact absurd rfl h
    | cons a rs ih =>
      intro htr _
      cases rs with
      | nil => simp [coeffLead, Coeff.val_cons, Coeff.val_nil]
      | cons b bs =>
        have htr_rs : coeffTrim (b :: bs) = b :: bs := by
          rw [coeffTrim_cons] at htr
          unfold coeffTrimStep at htr
          cases h : coeffTrim (b :: bs) with
          | nil =>
            rw [h] at htr
            split_ifs at htr
            simp at htr
          | cons u us =>
            rw [h] at htr
            exact (List.cons.inj htr).2
        have hlead := ih htr_rs (List.cons_ne_nil b bs)
        have hnz : Coeff.val (b :: bs) ≠ 0 := by
          intro hz
          have := (coeffIsZero_iff (b :: bs)).mpr hz
          simp [coeffIsZero, htr_rs] at this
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
  exact haux (coeffTrim g) (coeffTrim_idem g) htrim_ne

theorem leadInt_eq_mul {g : Coeff} (hg : coeffIsZero g = false) :
    let gt := coeffTrim g
    (leadInt g : ℚ) = (coeffDenom gt : ℚ) * RatCode.val (coeffLead gt) ∧ leadInt g ≠ 0 := by
  intro gt
  have htrim_ne : gt ≠ [] := by
    intro h; simp [coeffIsZero, gt, h] at hg
  have hmem : coeffLead gt ∈ gt := coeffLead_mem htrim_ne
  have hdvd : max 1 (coeffLead gt).2 ∣ coeffDenom gt := coeffDenom_dvd_mem hmem
  have hgt_p_ne : Coeff.val gt ≠ 0 := by
    intro h0
    have := (coeffIsZero_iff g).mpr (by rw [← coeffTrim_val g]; exact h0)
    rw [this] at hg; cases hg
  have hlead_ne : RatCode.val (coeffLead gt) ≠ 0 := by
    rw [coeffLead_val_eq_leadingCoeff hg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hgt_p_ne
  have hden_ne : (coeffDenom gt : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le Nat.zero_lt_one (coeffDenom_pos gt)).ne'
  have heq : (leadInt g : ℚ) = (coeffDenom gt : ℚ) * RatCode.val (coeffLead gt) := by
    unfold leadInt
    dsimp only [gt]
    by_cases hr2 : (coeffLead gt).2 = 0
    · simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat, hr2] at hlead_ne
    · have hmax : max 1 (coeffLead gt).2 = (coeffLead gt).2 :=
        max_eq_right (Nat.one_le_iff_ne_zero.mpr hr2)
      obtain ⟨k, hk⟩ := hdvd
      have hk_div : coeffDenom gt / max 1 (coeffLead gt).2 = k := by
        rw [hk, Nat.mul_div_cancel_left _ (by rw [hmax]; exact Nat.pos_of_ne_zero hr2)]
      dsimp only [gt] at *
      rw [hk_div, hk, hmax]
      simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
      have hr2_q : ((coeffLead (coeffTrim g)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr2
      push_cast
      field_simp [hr2_q]
  refine ⟨heq, ?_⟩
  intro hz
  rw [hz, Int.cast_zero] at heq
  exact mul_ne_zero hden_ne hlead_ne heq.symm

/-- Computably enumerate all `Coeff`s representing `L`-roots of a nonzero univariate polynomial `g`. -/
def univarRootsInL (q_L g : Coeff) : List Coeff :=
  if coeffIsZero g then [] else
  let gt := coeffTrim g
  let d := (coeffTrim q_L).length - 1
  let D := coeffDenom gt
  let S := coeffAbsSum gt
  let B_y := D * (S + 1)
  let M := coeffBoxBound q_L B_y
  let denom : ℤ := ((discBound q_L).factorial : ℤ) * leadInt g
  let cands := (listProd (List.replicate d (intBox M))).map (nsToCoeff q_L denom)
  let gL := gt.map (fun r => [r])
  cands.filter fun c => coeffIsZero (evalUnivarMod q_L gL c)

section Computability

@[local effect] theorem eff_intBox : OAI.NumberTheory.Transcendence.Effective.Eff intBox := by
  eff_intro M; unfold intBox; eff

@[local effect] theorem eff_listProd_int :
    OAI.NumberTheory.Transcendence.Effective.Eff (listProd (α := ℤ)) := by
  eff_intro xss
  unfold listProd
  eff_apply can_list_foldl <;> eff

@[local effect] theorem eff_listProd_coeff :
    OAI.NumberTheory.Transcendence.Effective.Eff (listProd (α := Coeff)) := by
  eff_intro xss
  unfold listProd
  eff_apply can_list_foldl <;> eff

end Computability

/-! ## 2. Soundness and Completeness of `univarRootsInL` -/

private theorem coeffAdd_eval_rb {L : Type} [Field L] [CharZero L] (p q : Coeff) (β : L) :
    Coeff.eval (coeffAdd p q) β = Coeff.eval p β + Coeff.eval q β := by
  rw [Coeff.eval_eq, coeffAdd_val, map_add, Coeff.eval_eq, Coeff.eval_eq]

private theorem coeffMul_eval_rb {L : Type} [Field L] [CharZero L] (p q : Coeff) (β : L) :
    Coeff.eval (coeffMul p q) β = Coeff.eval p β * Coeff.eval q β := by
  rw [Coeff.eval_eq, coeffMul_val, map_mul, Coeff.eval_eq, Coeff.eval_eq]

private theorem ratCode_val_cast {L : Type} [Field L] [CharZero L]
    (r : OAI.NumberTheory.EffectiveVojta.RatCode) :
    (RatCode.val r : L) = (r.1 : L) / (r.2 : L) := by
  simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]

private theorem norm_ratCode_le_natAbs (r : OAI.NumberTheory.EffectiveVojta.RatCode) :
    ‖(RatCode.val r : ℂ)‖ ≤ (r.1.natAbs : ℝ) := by
  rw [Complex.norm_ratCast]
  simp only [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat,
    Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div]
  by_cases hr2 : r.2 = 0
  · simp [hr2]
  · rw [← Int.cast_abs, Int.abs_eq_natAbs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr2)

/-- Soundness: every `c ∈ univarRootsInL q_L g` evaluates to a root of `g` in `L`. -/
theorem univarRootsInL_sound {L : Type} [Field L] [NumberField L]
    {q_L : Coeff} {β : L} (hqL : q_L.Represents β) {g c : Coeff}
    (hc : c ∈ univarRootsInL q_L g) :
    Polynomial.aeval (Coeff.eval c β) ((Coeff.val g).map (algebraMap ℚ L)) = 0 := by
  unfold univarRootsInL at hc
  split_ifs at hc with hgz
  · simp at hc
  simp only [List.mem_filter] at hc
  have hmod : Coeff.eval (((coeffTrim g).map (fun r => [r])).foldr
      (fun c_1 acc => coeffAdd c_1 (coeffMul c acc)) []) β = 0 := by
    have h1 := (coeffIsZero_coeffMod_iff hqL _).mp hc.2
    simpa [evalUnivarMod] using h1
  have hfold : ∀ (xs : Coeff) (x : Coeff),
      Coeff.eval ((xs.map (fun r => [r])).foldr (fun c_1 acc => coeffAdd c_1 (coeffMul x acc)) []) β =
      Polynomial.aeval (Coeff.eval x β) ((Coeff.val xs).map (algebraMap ℚ L)) := by
    intro xs x
    induction xs with
    | nil => simp [Coeff.val_nil, Coeff.eval_nil]
    | cons r rs ih =>
      simp only [List.map_cons, List.foldr_cons, coeffAdd_eval_rb, coeffMul_eval_rb,
        Coeff.eval_cons, Coeff.eval_nil, mul_zero, add_zero, Coeff.val_cons,
        Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
        map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ih]
      congr 1
      simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
  rw [hfold, coeffTrim_val] at hmod
  exact hmod

private theorem coeff_val_coeff_mem_rb (xs : Coeff) (j : ℕ) :
    (Coeff.val xs).coeff j = 0 ∨ ∃ r ∈ xs, (Coeff.val xs).coeff j = RatCode.val r := by
  induction xs generalizing j with
  | nil => left; simp [Coeff.val_nil]
  | cons a rest ih =>
    cases j with
    | zero =>
      right; refine ⟨a, List.mem_cons_self, ?_⟩
      simp [Coeff.val_cons]
    | succ k =>
      rcases ih k with h0 | ⟨r, hr, hcr⟩
      · left; simp [Coeff.val_cons, h0]
      · right; refine ⟨r, List.mem_cons_of_mem _ hr, ?_⟩
        simp [Coeff.val_cons, hcr]

private theorem isIntegral_leadingCoeff_mul_rb {L : Type} [Field L] [CharZero L]
    (Q : Polynomial ℤ) {z : L}
    (hz : Polynomial.aeval z (Q.map (algebraMap ℤ L)) = 0) :
    IsIntegral ℤ ((Q.leadingCoeff : L) * z) := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [Polynomial.leadingCoeff_zero]; exact isIntegral_zero
  set n := Q.natDegree
  set a : ℤ := Q.leadingCoeff
  have ha_ne : (a : L) ≠ 0 := Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
  by_cases hn0 : n = 0
  · have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
    rw [hQ_eq, Polynomial.map_C, Polynomial.aeval_C, eq_intCast] at hz
    simp at hz
    have h0 : Q.coeff 0 = 0 := Int.cast_injective hz
    exfalso; apply hQ0
    rw [hQ_eq, h0, map_zero]
  have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  let P : Polynomial ℤ :=
    Polynomial.X ^ n + ∑ j : Fin n, Polynomial.C (Q.coeff j.val * a ^ (n - 1 - j.val)) * Polynomial.X ^ j.val
  have hP_monic : P.Monic := by
    apply Polynomial.monic_X_pow_add
    have hdeg_sum : ∀ s : Finset (Fin n),
        (∑ j ∈ s, Polynomial.C (Q.coeff j.val * a ^ (n - 1 - j.val)) * Polynomial.X ^ j.val).degree <
          (n : WithBot ℕ) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons b s hb ih =>
        rw [Finset.sum_cons]
        refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ih)
        calc (Polynomial.C (Q.coeff b.val * a ^ (n - 1 - b.val)) * Polynomial.X ^ b.val).degree
            ≤ (Polynomial.C (Q.coeff b.val * a ^ (n - 1 - b.val))).degree +
                (Polynomial.X ^ b.val : Polynomial ℤ).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (b.val : WithBot ℕ) :=
              add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le b.val)
          _ = (b.val : WithBot ℕ) := zero_add _
          _ < (n : WithBot ℕ) := WithBot.coe_lt_coe.mpr b.isLt
    exact hdeg_sum Finset.univ
  have hP_eval : Polynomial.aeval ((a : L) * z) P = 0 := by
    have hscale : Polynomial.aeval ((a : L) * z) P =
        (a : L) ^ (n - 1) * Polynomial.aeval z (Q.map (algebraMap ℤ L)) := by
      rw [show P = Polynomial.X ^ n +
          ∑ j : Fin n, Polynomial.C (Q.coeff j.val * a ^ (n - 1 - j.val)) * Polynomial.X ^ j.val from rfl,
        map_add, map_pow, Polynomial.aeval_X, map_sum,
        Polynomial.aeval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
        Finset.sum_range_succ, Polynomial.coeff_map, Polynomial.coeff_natDegree]
      simp only [eq_intCast, smul_eq_mul, mul_add]
      rw [show Q.natDegree = n from rfl]
      conv_rhs => rw [add_comm]
      congr 1
      · rw [mul_pow, show Q.leadingCoeff = a from rfl, ← mul_assoc, ← pow_succ,
          Nat.sub_add_cancel hn_pos]
      · rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro j _
        simp only [map_mul, map_pow, Polynomial.aeval_X, eq_intCast,
          Polynomial.coeff_map, mul_pow]
        have hpow : (a : L) ^ (n - 1) = (a : L) ^ (n - 1 - j.val) * (a : L) ^ j.val := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ n - 1)]
        rw [map_intCast, hpow]
        push_cast; ring
    rw [hscale, hz, mul_zero]
  exact ⟨P, hP_monic, hP_eval⟩

/-- Completeness: every root `z ∈ L` of a nonzero `g : Coeff` appears in `univarRootsInL q_L g`. -/
theorem univarRootsInL_complete {L : Type} [Field L] [NumberField L]
    {q_L : Coeff} {β : L} (hqL : q_L.Represents β) {g : Coeff}
    (hgz : coeffIsZero g = false) {z : L}
    (hroot : Polynomial.aeval z ((Coeff.val g).map (algebraMap ℚ L)) = 0) :
    ∃ c ∈ univarRootsInL q_L g, Coeff.eval c β = z := by
  let gt := coeffTrim g
  have hgt_ne : gt ≠ [] := by intro h; simp [coeffIsZero, gt, h] at hgz
  obtain ⟨hlead_eq, hlead_ne⟩ := leadInt_eq_mul hgz
  have hgt_val : Coeff.val gt = Coeff.val g := coeffTrim_val g
  have hgt_p_ne : Coeff.val gt ≠ 0 := by
    intro h0
    have := (coeffIsZero_iff g).mpr (by rw [← hgt_val]; exact h0)
    rw [this] at hgz; cases hgz
  -- `leadInt g * z` is integral over `ℤ` and bounded by `coeffDenom gt * (coeffAbsSum gt + 1)`.
  have hy_int : IsIntegral ℤ ((leadInt g : L) * z) := by
    let D := coeffDenom gt
    let P_q : Polynomial ℚ := (D : ℚ) • Coeff.val gt
    have hP_int_coeffs : ∀ j, ∃ m : ℤ, (m : ℚ) = P_q.coeff j := by
      intro j
      simp only [P_q, Polynomial.coeff_smul, smul_eq_mul]
      rcases coeff_val_coeff_mem_rb gt j with h0 | ⟨r, hr, hcr⟩
      · exact ⟨0, by simp [h0]⟩
      · obtain ⟨m, hm⟩ := coeffDenom_int_mul hr
        exact ⟨m, by rw [hcr, mul_comm]; exact hm⟩
    choose f_int hf_int using hP_int_coeffs
    let Q : Polynomial ℤ :=
      ∑ j ∈ Finset.range (P_q.natDegree + 1), Polynomial.monomial j (f_int j)
    have hQ_map : Q.map (algebraMap ℤ ℚ) = P_q := by
      ext j
      simp only [Q, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        eq_intCast]
      by_cases hj : j ≤ P_q.natDegree
      · rw [Finset.sum_eq_single j (fun b _ hbj => by simp [hbj]) (fun h => by
          exfalso; apply h; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), ite_eq_left rfl]
        exact hf_int j
      · rw [Finset.sum_eq_zero (fun b hb => by
          have hb_lt := Finset.mem_range.mp hb
          simp [show b ≠ j by omega]), Int.cast_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    have hQ_eval : Polynomial.aeval z (Q.map (algebraMap ℤ L)) = 0 := by
      have hmap : Q.map (algebraMap ℤ L) = (Q.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L) := by
        rw [Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
      rw [hmap, hQ_map]
      dsimp only [P_q]
      rw [Polynomial.map_smul, Polynomial.smul_eq_C_mul, map_mul, hgt_val, hroot, mul_zero]
    have hQ_lead : Q.leadingCoeff = leadInt g := by
      have hlead_q : (Q.leadingCoeff : ℚ) = (leadInt g : ℚ) := by
        rw [← eq_intCast (algebraMap ℤ ℚ), ← Polynomial.leadingCoeff_map_of_injective Int.cast_injective,
          hQ_map]
        dsimp only [P_q]
        rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          hlead_eq, coeffLead_val_eq_leadingCoeff hgz]
      exact Int.cast_injective hlead_q
    rw [← hQ_lead]
    exact isIntegral_leadingCoeff_mul_rb Q hQ_eval
  have hy_bdd : ∀ σ : L →+* ℂ,
      ‖σ ((leadInt g : L) * z)‖ ≤ ((coeffDenom gt * (coeffAbsSum gt + 1) : ℕ) : ℝ) := by
    intro σ
    rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    by_cases hz : ‖σ z‖ ≤ 1
    · calc |(leadInt g : ℝ)| * ‖σ z‖
          ≤ |(leadInt g : ℝ)| * 1 := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
        _ = |(leadInt g : ℝ)| := mul_one _
        _ ≤ (coeffDenom gt : ℝ) * (coeffAbsSum gt : ℝ) := by
            rw [show |(leadInt g : ℝ)| = ‖(leadInt g : ℂ)‖ from (Complex.norm_intCast _).symm,
              show (leadInt g : ℂ) = ((leadInt g : ℚ) : ℂ) by simp,
              hlead_eq, Rat.cast_mul, Rat.cast_natCast, norm_mul, Complex.norm_natCast]
            gcongr
            have hmem_le : ∀ {p : Coeff} {r : OAI.NumberTheory.EffectiveVojta.RatCode},
                r ∈ p → ‖(RatCode.val r : ℂ)‖ ≤ (coeffAbsSum p : ℝ) := by
              intro p r hr
              induction p with
              | nil => cases hr
              | cons r0 rs ih =>
                simp only [coeffAbsSum, List.foldr_cons, Nat.cast_add]
                rcases List.mem_cons.mp hr with rfl | hrs
                · exact le_add_of_le_of_nonneg (norm_ratCode_le_natAbs _) (Nat.cast_nonneg _)
                · exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (ih hrs)
            exact hmem_le (coeffLead_mem hgt_ne)
        _ ≤ ((coeffDenom gt * (coeffAbsSum gt + 1) : ℕ) : ℝ) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (coeffDenom gt)]
    · push Not at hz
      -- Standard Cauchy bound when `1 < ‖σ z‖`
      have hσ_root : Polynomial.aeval (σ z) ((Coeff.val gt).map (algebraMap ℚ ℂ)) = 0 := by
        have h1 := congrArg σ hroot
        rw [map_zero, ← hgt_val, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map] at h1
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        rw [show (algebraMap ℂ ℂ).comp (algebraMap ℚ ℂ) = (σ.comp (algebraMap L L)).comp (algebraMap ℚ L) from
          Subsingleton.elim _ _]
        exact h1
      set n := (Coeff.val gt).natDegree
      set w : ℂ := σ z
      have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hz
      have hsum : ((Coeff.val gt).coeff n : ℂ) * w ^ n =
          - ∑ j ∈ Finset.range n, ((Coeff.val gt).coeff j : ℂ) * w ^ j := by
        have heq := hσ_root
        rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective
          (RingHom.injective (algebraMap ℚ ℂ)), Finset.sum_range_succ] at heq
        have heq' := eq_neg_of_add_eq_zero_right heq
        simpa [w, n] using heq'
      have hle_norm : ‖((Coeff.val gt).coeff n : ℂ)‖ * ‖w‖ ^ n ≤
          (coeffAbsSum gt : ℝ) * ‖w‖ ^ (n - 1) := by
        rw [← norm_pow, ← norm_mul, hsum, norm_neg]
        calc ‖∑ j ∈ Finset.range n, ((Coeff.val gt).coeff j : ℂ) * w ^ j‖
            ≤ ∑ j ∈ Finset.range n, ‖((Coeff.val gt).coeff j : ℂ) * w ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range n, ‖((Coeff.val gt).coeff j : ℂ)‖ * ‖w‖ ^ (n - 1) := by
              apply Finset.sum_le_sum; intro j hj
              rw [norm_mul, norm_pow]
              gcongr
              · exact hz.le
              · exact Nat.le_pred_of_lt (Finset.mem_range.mp hj)
          _ = (∑ j ∈ Finset.range n, ‖((Coeff.val gt).coeff j : ℂ)‖) * ‖w‖ ^ (n - 1) := by
              rw [Finset.sum_mul]
          _ ≤ (coeffAbsSum gt : ℝ) * ‖w‖ ^ (n - 1) := by
              gcongr
              -- `∑ j < n, ‖coeff j‖ ≤ coeffAbsSum gt`
              have hlen := coeffTrim_length_eq_natDegree_succ hgt_p_ne
              rw [coeffTrim_idem] at hlen
              dsimp only [gt, n] at hlen ⊢
              have hle_len : (Coeff.val (coeffTrim g)).natDegree ≤ (coeffTrim g).length := by
                rw [hlen]; exact Nat.le_succ _
              clear hsum hσ_root hz hw_pos
              have hsum_all : ∀ (xs : Coeff) (m : ℕ), m ≤ xs.length →
                  ∑ j ∈ Finset.range m, ‖((Coeff.val xs).coeff j : ℂ)‖ ≤ (coeffAbsSum xs : ℝ) := by
                intro xs
                induction xs with
                | nil =>
                  intro m hm
                  have : m = 0 := by simpa using hm
                  subst this; simp [coeffAbsSum]
                | cons r rs ih =>
                  intro m hm
                  cases m with
                  | zero => simp [coeffAbsSum]; positivity
                  | succ m =>
                    rw [Finset.sum_range_succ', Coeff.val_cons, Polynomial.coeff_add,
                      Polynomial.coeff_C, ite_eq_left rfl, mul_comm Polynomial.X,
                      Polynomial.coeff_mul_X_zero, add_zero]
                    simp only [coeffAbsSum, List.foldr_cons, Nat.cast_add]
                    have hm' : m ≤ rs.length := by simpa using hm
                    have htail := ih m hm'
                    have hshift : ∀ j ∈ Finset.range m,
                        ‖((Polynomial.C r.val + Coeff.val rs * Polynomial.X).coeff (j + 1) : ℂ)‖ =
                          ‖((Coeff.val rs).coeff j : ℂ)‖ := by
                      intro j _
                      rw [Polynomial.coeff_add, Polynomial.coeff_C,
                        ite_eq_right (Nat.succ_ne_zero j), zero_add, Polynomial.coeff_mul_X]
                    rw [Finset.sum_congr rfl hshift, add_comm (r.1.natAbs : ℝ)]
                    exact add_le_add htail (norm_ratCode_le_natAbs r)
              exact hsum_all gt n hle_len
      have hn_pos : 1 ≤ n := by
        by_contra hn0
        have : n = 0 := by omega
        rw [this, pow_zero, mul_one] at hsum
        simp only [Finset.range_zero, Finset.sum_empty, neg_zero] at hsum
        have : (Coeff.val gt).coeff 0 = 0 := by exact_mod_cast hsum
        exact hgt_p_ne (Polynomial.ext fun k => by
          by_cases hk : k = 0
          · subst hk; exact this
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      have hpow : ‖w‖ ^ n = ‖w‖ * ‖w‖ ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn_pos]
      rw [hpow, ← mul_assoc] at hle_norm
      have hpow_pos : 0 < ‖w‖ ^ (n - 1) := pow_pos hw_pos _
      have hle_w : ‖((Coeff.val gt).coeff n : ℂ)‖ * ‖w‖ ≤ (coeffAbsSum gt : ℝ) :=
        le_of_mul_le_mul_right hle_norm hpow_pos
      have hlead_c : (leadInt g : ℝ) = (coeffDenom gt : ℝ) * (((Coeff.val gt).coeff n : ℚ) : ℝ) := by
        have hq : (leadInt g : ℚ) = (coeffDenom gt : ℚ) * (Coeff.val gt).coeff n := by
          rw [hlead_eq, coeffLead_val_eq_leadingCoeff hgz]; rfl
        have := congrArg (algebraMap ℚ ℝ) hq
        simpa using this
      rw [show |(leadInt g : ℝ)| = (coeffDenom gt : ℝ) * ‖((Coeff.val gt).coeff n : ℂ)‖ by
        rw [hlead_c, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Complex.norm_ratCast]]
      rw [mul_assoc]
      calc (coeffDenom gt : ℝ) * (‖((Coeff.val gt).coeff n : ℂ)‖ * ‖w‖)
          ≤ (coeffDenom gt : ℝ) * (coeffAbsSum gt : ℝ) :=
            mul_le_mul_of_nonneg_left hle_w (Nat.cast_nonneg _)
        _ ≤ ((coeffDenom gt * (coeffAbsSum gt + 1) : ℕ) : ℝ) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (coeffDenom gt)]
  -- Apply `traceGram_adjugate_integral`
  obtain ⟨ns, hns_eq, hns_bdd⟩ :=
    traceGram_adjugate_integral hqL hy_int (coeffDenom gt * (coeffAbsSum gt + 1)) hy_bdd
  let nsList := List.ofFn ns
  let denom : ℤ := ((discBound q_L).factorial : ℤ) * leadInt g
  have hdenom_ne : denom ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)) hlead_ne
  let c := nsToCoeff q_L denom nsList
  have hc_eval : Coeff.eval c β = z := by
    rw [nsToCoeff_eval q_L hdenom_ne nsList β]
    have hsum : (∑ j : Fin nsList.length, (nsList[j] : L) * ((coeffDenom q_L : L) * β) ^ j.val) =
        ∑ j : Fin (Module.finrank ℚ L), (ns j : L) * ((coeffDenom q_L : L) * β) ^ j.val := by
      refine Finset.sum_bij (fun j _ => Fin.cast (by simp [nsList]) j)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨Fin.cast (by simp [nsList]) j, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j _ => by simp only [nsList, Fin.getElem_fin]; rw [List.getElem_ofFn]; rfl)
    rw [hsum, ← hns_eq]
    have hfac_ne : ((discBound q_L).factorial : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hlead_L : (leadInt g : L) ≠ 0 := Int.cast_ne_zero.mpr hlead_ne
    simp only [denom, Int.cast_mul, Int.cast_natCast]
    field_simp [hfac_ne, hlead_L]
  refine ⟨c, ?_, hc_eval⟩
  unfold univarRootsInL
  rw [ite_eq_right (by simp [hgz])]
  simp only [List.mem_filter, List.mem_map]
  refine ⟨⟨nsList, mem_listProd_iff.mpr ?_, rfl⟩, ?_⟩
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [nsList, coeffTrim_deg_eq_finrank hqL], fun j hj1 hj2 => ?_⟩
    simp only [nsList, List.get_eq_getElem, List.getElem_ofFn, List.getElem_replicate]
    exact mem_intBox_iff.mpr (hns_bdd ⟨j, by simpa [nsList] using hj1⟩)
  · have hfold : ∀ (xs : Coeff) (x : Coeff),
        Coeff.eval ((xs.map (fun r => [r])).foldr (fun c_1 acc => coeffAdd c_1 (coeffMul x acc)) []) β =
        Polynomial.aeval (Coeff.eval x β) ((Coeff.val xs).map (algebraMap ℚ L)) := by
      intro xs x
      induction xs with
      | nil => simp [Coeff.val_nil, Coeff.eval_nil]
      | cons r rs ih =>
        simp only [List.map_cons, List.foldr_cons, coeffAdd_eval_rb, coeffMul_eval_rb,
          Coeff.eval_cons, Coeff.eval_nil, mul_zero, add_zero, Coeff.val_cons,
          Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
          map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ih]
        congr 1
        simp [RatCode.val, OAI.NumberTheory.Transcendence.Effective.decodeRat]
    unfold evalUnivarMod
    rw [coeffIsZero_coeffMod_iff hqL]
    change Coeff.eval (((coeffTrim g).map (fun r => [r])).foldr
      (fun c_1 acc => coeffAdd c_1 (coeffMul c acc)) []) β = 0
    rw [hfold, hc_eval, hgt_val, hroot]

/-! ## 3. Candidate point enumeration and projective height bound -/

/-- Collect all certified nonzero univariate elimination polynomials for `(i, k)`. -/
def collectChartPolys (cert : CanonCert) (ec : ElimCert) (i k : ℕ) : List Coeff :=
  let g_ec := ((ec.getD i []).getD k ([], (0, []))).1
  let gs_oc := (cert.2.1.getD i ((0, []), [])).2.map fun oc =>
    (oc.2.2.1.2.getD k ([], (0, []))).1
  g_ec :: gs_oc

/-- Candidate `L`-coordinates for `(i, k)`. -/
def candCoords (q_L : Coeff) (cert : CanonCert) (ec : ElimCert) (i k : ℕ) : List Coeff :=
  (collectChartPolys cert ec i k).flatMap (univarRootsInL q_L)

/-- Candidate `L`-points on chart `i`. -/
def chartPoints (emb_KL q_L : Coeff) (Fs : List Poly) (cert : CanonCert) (ec : ElimCert)
    (n i : ℕ) : List (List Coeff) :=
  let Fs_L := baseChangeCurve emb_KL q_L Fs
  let coordLists := (List.range n).map fun k =>
    if k == i then [[(1, 1)]] else candCoords q_L cert ec i k
  (listProd coordLists).filter fun pt =>
    Fs_L.all fun F => coeffIsZero (polyEvalAtPoint q_L F pt)

/-- Deduplicate a list of projective coordinate tuples modulo `polyScaledEq q_L`. -/
def dedupProj (q_L : Coeff) (pts : List (List Coeff)) : List (List Coeff) :=
  pts.foldl (fun acc pt => if acc.any (polyScaledEq q_L pt) then acc else acc ++ [pt]) []

/-- Complete, deduplicated list of `L`-rational points on the curve. -/
def enumeratePoints (inp : CurveInput) (cert : CanonCert) (ec : ElimCert) : List (List Coeff) :=
  let emb_KL := inp.1.1.2
  let q_L := inp.1.2
  let n := inp.2.1
  let Fs := inp.2.2
  dedupProj q_L ((List.range n).flatMap (chartPoints emb_KL q_L Fs cert ec n))

/-- Upper bound on the `projectiveHeight` of a single point `pt : List Coeff` over `L`. -/
def ptHeightBound (q_L : Coeff) (pt : List Coeff) : ℕ :=
  let D_pt := pt.foldl (fun acc c => acc * coeffDenom c) 1
  let S_pt := pt.foldl (fun acc c => acc + coeffAbsSum c) 0
  let maxLen := pt.foldl (fun acc c => max acc c.length) 0
  let D_full := D_pt * (coeffDenom q_L) ^ maxLen
  D_full * (S_pt + 1) * (cauchyBound q_L) ^ maxLen + 1

/-- Computable upper bound on `projectiveHeight` across all points in `pts`. -/
def maxPointHeightBound (q_L : Coeff) (pts : List (List Coeff)) : ℕ :=
  pts.foldl (fun acc pt => max acc (ptHeightBound q_L pt)) 0

section MoreComputability

@[local effect] private theorem eff_coeffTrim_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff coeffTrim :=
  eff_iff_computable.mpr computable_coeffTrim

@[local effect] private theorem eff_coeffIsZero_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff coeffIsZero :=
  eff_iff_computable.mpr computable_coeffIsZero

@[local effect] private theorem eff_coeffDenom_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff coeffDenom :=
  eff_iff_computable.mpr computable_coeffDenom

@[local effect] private theorem eff_coeffAbsSum_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff coeffAbsSum :=
  eff_iff_computable.mpr computable_coeffAbsSum

@[local effect] private theorem eff_cauchyBound_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff cauchyBound :=
  eff_iff_computable.mpr computable_cauchyBound

@[local effect] private theorem eff_discBound_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff discBound :=
  eff_iff_computable.mpr computable_discBound

@[local effect] private theorem eff_coeffBoxBound_pair_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (fun p : Coeff × ℕ => coeffBoxBound p.1 p.2) :=
  eff_iff_computable.mpr computable_coeffBoxBound

@[local effect] private theorem eff_coeffBoxBound_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff coeffBoxBound := by
  eff_intro q B
  change OAI.NumberTheory.Transcendence.Effective.Runs _ _
    (OAI.NumberTheory.Transcendence.Effective.getE ((fun p : Coeff × ℕ => coeffBoxBound p.1 p.2) (q, B)))
  eff

private theorem coeffLead_eq_reverse_head (p : Coeff) :
    coeffLead p = p.reverse.head?.getD (0, 1) := by
  induction p with
  | nil => simp [coeffLead]
  | cons a rs ih =>
    cases rs with
    | nil => simp [coeffLead]
    | cons b bs =>
      change coeffLead (b :: bs) = _
      rw [ih, List.reverse_cons]
      cases h : (b :: bs).reverse with
      | nil =>
        exfalso
        have hlen := congrArg List.length h
        simp at hlen
      | cons x xs => simp

@[local effect] private theorem eff_coeffLead_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff coeffLead := by
  eff_intro p
  rw [coeffLead_eq_reverse_head]
  eff

@[local effect] private theorem eff_evalUnivarMod_pair_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (fun p : (Coeff × List Coeff) × Coeff =>
      evalUnivarMod p.1.1 p.1.2 p.2) :=
  eff_iff_computable.mpr computable_evalUnivarMod

@[local effect] private theorem eff_evalUnivarMod_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff evalUnivarMod := by
  eff_intro q xs x
  change OAI.NumberTheory.Transcendence.Effective.Runs _ _
    (OAI.NumberTheory.Transcendence.Effective.getE
      ((fun p : (Coeff × List Coeff) × Coeff => evalUnivarMod p.1.1 p.1.2 p.2) ((q, xs), x)))
  eff

@[local effect] private theorem eff_baseChangeCurve_pair_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (fun p : (Coeff × Coeff) × List Poly =>
      baseChangeCurve p.1.1 p.1.2 p.2) :=
  eff_iff_computable.mpr computable_baseChangeCurve

@[local effect] private theorem eff_baseChangeCurve_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff baseChangeCurve := by
  eff_intro e q fs
  change OAI.NumberTheory.Transcendence.Effective.Runs _ _
    (OAI.NumberTheory.Transcendence.Effective.getE
      ((fun p : (Coeff × Coeff) × List Poly => baseChangeCurve p.1.1 p.1.2 p.2) ((e, q), fs)))
  eff

@[local effect] private theorem eff_polyEvalAtPoint_pair_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (fun p : (Coeff × Poly) × List Coeff =>
      polyEvalAtPoint p.1.1 p.1.2 p.2) :=
  eff_iff_computable.mpr computable_polyEvalAtPoint

@[local effect] private theorem eff_polyEvalAtPoint_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff polyEvalAtPoint := by
  eff_intro q f pt
  change OAI.NumberTheory.Transcendence.Effective.Runs _ _
    (OAI.NumberTheory.Transcendence.Effective.getE
      ((fun p : (Coeff × Poly) × List Coeff => polyEvalAtPoint p.1.1 p.1.2 p.2) ((q, f), pt)))
  eff

@[local effect] private theorem eff_polyScaledEq_pair_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (fun p : (Coeff × List Coeff) × List Coeff =>
      polyScaledEq p.1.1 p.1.2 p.2) :=
  eff_iff_computable.mpr computable_polyScaledEq

@[local effect] private theorem eff_polyScaledEq_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff polyScaledEq := by
  eff_intro q u v
  change OAI.NumberTheory.Transcendence.Effective.Runs _ _
    (OAI.NumberTheory.Transcendence.Effective.getE
      ((fun p : (Coeff × List Coeff) × List Coeff => polyScaledEq p.1.1 p.1.2 p.2) ((q, u), v)))
  eff

@[local effect] private theorem eff_intBox_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff intBox := by
  eff_intro M; unfold intBox; eff

@[local effect] private theorem eff_listProd_int_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (listProd (α := ℤ)) := by
  eff_intro xss
  unfold listProd
  eff_apply can_list_foldl <;> eff

@[local effect] private theorem eff_listProd_coeff_rb :
    OAI.NumberTheory.Transcendence.Effective.Eff (listProd (α := Coeff)) := by
  eff_intro xss
  unfold listProd
  eff_apply can_list_foldl <;> eff

@[local effect] theorem eff_nsToCoeff :
    OAI.NumberTheory.Transcendence.Effective.Eff nsToCoeff := by
  eff_intro q_L D ns; unfold nsToCoeff; eff

@[local effect] theorem eff_leadInt :
    OAI.NumberTheory.Transcendence.Effective.Eff leadInt := by
  eff_intro g; unfold leadInt; eff

@[local effect] theorem eff_univarRootsInL :
    OAI.NumberTheory.Transcendence.Effective.Eff univarRootsInL := by
  eff_intro q_L g; unfold univarRootsInL; eff

@[local effect] theorem eff_collectChartPolys :
    OAI.NumberTheory.Transcendence.Effective.Eff collectChartPolys := by
  eff_intro cert ec i k; unfold collectChartPolys; eff

@[local effect] theorem eff_candCoords :
    OAI.NumberTheory.Transcendence.Effective.Eff candCoords := by
  eff_intro q_L cert ec i k; unfold candCoords; eff

@[local effect] theorem eff_chartPoints :
    OAI.NumberTheory.Transcendence.Effective.Eff chartPoints := by
  eff_intro emb_KL q_L Fs cert ec n i; unfold chartPoints; eff

@[local effect] theorem eff_dedupProj :
    OAI.NumberTheory.Transcendence.Effective.Eff dedupProj := by
  eff_intro q_L pts
  unfold dedupProj
  eff_apply can_list_foldl <;> eff

theorem computable_enumeratePoints :
    Computable (fun x : CurveInput × CanonCert × ElimCert => enumeratePoints x.1 x.2.1 x.2.2) := by
  refine eff_iff_computable.mp ?_
  eff_intro x
  unfold enumeratePoints
  eff

@[local effect] private theorem eff_maxPointHeightBound :
    OAI.NumberTheory.Transcendence.Effective.Eff maxPointHeightBound := by
  eff_intro q_L pts
  unfold maxPointHeightBound ptHeightBound
  eff_apply can_list_foldl <;> eff

theorem computable_maxPointHeightBound : Computable₂ maxPointHeightBound := by
  refine eff_iff_computable.mp ?_
  eff_intro p
  eff

end MoreComputability

/-! ## 4. Deduplication, Soundness, Completeness, and Height Bounds -/

private theorem dedupProj_spec {L : Type} [Field L] [NumberField L]
    {q_L : Coeff} {β : L} (hqL : q_L.Represents β)
    (pts : List (List Coeff))
    (hpts : ∀ u ∈ pts, u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0) :
    (∀ pt ∈ dedupProj q_L pts, pt ∈ pts) ∧
    (∀ pt ∈ pts, ∃ pt' ∈ dedupProj q_L pts, polyScaledEq q_L pt pt' = true) ∧
    (dedupProj q_L pts).Pairwise (fun u v => polyScaledEq q_L u v = false) := by
  have hsym : ∀ u v, polyScaledEq q_L u v = true → polyScaledEq q_L v u = true := by
    intro u v huv
    rw [polyScaledEq_iff hqL] at huv ⊢
    rcases huv with ⟨hlen, hu, hv, s, hs, heq⟩
    refine ⟨hlen.symm, hv, hu, s⁻¹, inv_ne_zero hs, fun j hj => ?_⟩
    rw [heq j (hlen ▸ hj), inv_mul_cancel_left₀ hs]
  have hrefl : ∀ u, u.length > 0 → (∃ c ∈ u, Coeff.eval c β ≠ 0) → polyScaledEq q_L u u = true := by
    intro u _ hu
    rw [polyScaledEq_iff hqL]
    exact ⟨rfl, hu, hu, 1, one_ne_zero, fun j _ => by simp⟩
  have hfold : ∀ (xs acc : List (List Coeff)),
      acc.Pairwise (fun u v => polyScaledEq q_L u v = false) →
      (∀ u ∈ acc, u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0) →
      (∀ u ∈ xs, u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0) →
      let res := xs.foldl (fun a pt => if a.any (polyScaledEq q_L pt) then a else a ++ [pt]) acc
      (∀ pt ∈ res, pt ∈ xs ∨ pt ∈ acc) ∧
      (∀ pt ∈ xs ++ acc, ∃ pt' ∈ res, polyScaledEq q_L pt pt' = true) ∧
      res.Pairwise (fun u v => polyScaledEq q_L u v = false) := by
    intro xs
    induction xs with
    | nil =>
      intro acc hpw hacc _
      refine ⟨fun pt h => Or.inr h, fun pt h => ?_, hpw⟩
      simp only [List.nil_append] at h
      obtain ⟨h1, h2⟩ := hacc pt h
      exact ⟨pt, h, hrefl pt h1 h2⟩
    | cons x xs ih =>
      intro acc hpw hacc hxs
      have hx_prop := hxs x (by simp)
      have hxs' : ∀ u ∈ xs, u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0 :=
        fun u hu => hxs u (by simp [hu])
      rw [List.foldl_cons]
      split_ifs with hany
      · have ih' := ih acc hpw hacc hxs'
        refine ⟨fun pt h => ?_, fun pt h => ?_, ih'.2.2⟩
        · rcases ih'.1 pt h with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h1
        · simp only [List.mem_append, List.mem_cons] at h
          rcases h with (rfl | h1) | h1
          · obtain ⟨pt', hpt'_mem, hpt'_eq⟩ := List.any_eq_true.mp hany
            obtain ⟨r, hr_mem, hr_eq⟩ := ih'.2.1 pt' (by simp [hpt'_mem])
            refine ⟨r, hr_mem, ?_⟩
            rw [polyScaledEq_iff hqL] at hpt'_eq hr_eq ⊢
            rcases hpt'_eq with ⟨l1, u1, v1, s1, hs1, h1⟩
            rcases hr_eq with ⟨l2, u2, v2, s2, hs2, h2⟩
            refine ⟨l1.trans l2, u1, v2, s1 * s2, mul_ne_zero hs1 hs2, fun j hj => ?_⟩
            rw [h1 j hj, h2 j (l1 ▸ hj), mul_assoc]
          · exact ih'.2.1 pt (by simp [h1])
          · exact ih'.2.1 pt (by simp [h1])
      · have hpw' : (acc ++ [x]).Pairwise (fun u v => polyScaledEq q_L u v = false) := by
          rw [List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb
          rw [hb]
          exact Bool.eq_false_iff.mpr fun h => hany (List.any_eq_true.mpr ⟨a, ha, hsym a x h⟩)
        have hacc' : ∀ u ∈ acc ++ [x], u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0 := by
          intro u hu
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with h | rfl
          · exact hacc u h
          · exact hx_prop
        have ih' := ih (acc ++ [x]) hpw' hacc' hxs'
        refine ⟨fun pt h => ?_, fun pt h => ?_, ih'.2.2⟩
        · rcases ih'.1 pt h with h1 | h1
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inr h1
            · exact Or.inl List.mem_cons_self
        · simp only [List.mem_append, List.mem_cons] at h
          rcases h with (rfl | h1) | h1
          · exact ih'.2.1 pt (by simp)
          · exact ih'.2.1 pt (by simp [h1])
          · exact ih'.2.1 pt (by simp [h1])
  have hres := hfold pts [] List.Pairwise.nil (fun _ h => by cases h) hpts
  refine ⟨fun pt h => ?_, fun pt h => ?_, hres.2.2⟩
  · rcases hres.1 pt h with h1 | h1
    · exact h1
    · cases h1
  · exact hres.2.1 pt (by simp [h])

private theorem evalOs_germOs_specMap_root {X : Scheme.{0}} {U : X.Opens} (haff : IsAffineOpen U)
    {F : Type} [Field F] (φ : Γ(X, U) →+* F) (s : Γ(X, U)) :
    let x_hom : Sp F ⟶ X := Spec.map (CommRingCat.ofHom φ) ≫ haff.isoSpec.inv ≫ U.ι
    let x_pt : X.pt F := ⟨x_hom⟩
    have hx : x_pt.support ∈ U := by
      change (U.ι.base ((haff.isoSpec.inv.base ((Spec.map (CommRingCat.ofHom φ)).base _)))) ∈ U
      exact ((haff.isoSpec.inv.base ((Spec.map (CommRingCat.ofHom φ)).base _))).2
    x_pt.evalOs (X.germOs U x_pt.support hx s) = φ s := by
  intro x_hom x_pt hx
  let q_pt : (Spec (.of Γ(X, U))).pt F := ⟨Spec.map (CommRingCat.ofHom φ)⟩
  have htop : (haff.isoSpec.inv ≫ U.ι) ⁻¹ᵁ U = ⊤ := by ext z; simp
  have h_le : ⊤ ≤ (haff.isoSpec.inv ≫ U.ι) ⁻¹ᵁ U := le_of_eq htop.symm
  have hq_ev : x_pt.evalOs (X.germOs U x_pt.support hx s) =
      q_pt.evalOs ((Spec (.of Γ(X, U))).germOs ⊤ q_pt.support trivial
        (((haff.isoSpec.inv ≫ U.ι).appLE U ⊤ h_le).hom s)) := by
    have hx' : (haff.isoSpec.inv ≫ U.ι) q_pt.support ∈ U := hx
    change ((haff.isoSpec.inv ≫ U.ι).pt q_pt).evalOs
      (X.germOs U ((haff.isoSpec.inv ≫ U.ι).pt q_pt).support hx s) = _
    rw [Scheme.pt.evalOs_pt]
    change q_pt.evalOs ((haff.isoSpec.inv ≫ U.ι).mapOs q_pt.support
      (X.germOs U ((haff.isoSpec.inv ≫ U.ι) q_pt.support) hx' s)) = _
    rw [Scheme.Hom.mapOs_germOs]
    congr 1
    exact ((Spec (.of Γ(X, U))).germOs_res (homOfLE h_le) q_pt.support trivial
      (((haff.isoSpec.inv ≫ U.ι).app U).hom s)).symm
  rw [hq_ev]
  have h_iso_app : (((haff.isoSpec.inv ≫ U.ι).appLE U ⊤ h_le).hom s) =
      (Scheme.ΓSpecIso (.of Γ(X, U))).inv.hom s := by
    have h_eq : (haff.isoSpec.inv ≫ U.ι).appLE U ⊤ h_le =
        (Scheme.ΓSpecIso (.of Γ(X, U))).inv := by
      rw [← Scheme.Hom.appLE_appTop haff.isoSpec.inv U.ι U U.ι_preimage_self.ge,
        ← U.topIso_inv_eq_appLE, haff.isoSpec_inv_appTop]
      simp only [Iso.inv_hom_id_assoc]
      rfl
    rw [h_eq]
  rw [h_iso_app]
  change q_pt.evalOs ((Spec (.of Γ(X, U))).germOs ⊤ q_pt.support trivial (Sp.global s)) = φ s
  rw [← Sp.raw_eq_germ]
  change q_pt.eval (Sp.raw s) = φ s
  rw [Sp.eval_raw]
  change (Sp.pt φ).toRingHom s = φ s
  rw [Sp.toRingHom_pt]

private theorem rawPoints_valid
    (emb_KL q_L : Coeff) (Fs : List Poly) (cert : CanonCert) (ec : ElimCert) (n : ℕ) :
    ∀ pt ∈ (List.range n).flatMap (chartPoints emb_KL q_L Fs cert ec n),
      pt.length = n ∧ ∃ i : ℕ, ∃ _hi : i < n, pt.getD i [] = [(1, 1)] := by
  intro pt hpt
  simp only [List.mem_flatMap, List.mem_range, chartPoints, List.mem_filter] at hpt
  rcases hpt with ⟨i, hi, hprod, _⟩
  rw [mem_listProd_iff] at hprod
  have hlen : pt.length = n := by simpa using hprod.length_eq
  refine ⟨hlen, i, hi, ?_⟩
  have hel := (List.forall₂_iff_get.mp hprod).2 i (hlen ▸ hi) (by simp [hi])
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, beq_self_eq_true,
    ↓reduceIte, List.mem_singleton] at hel
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some, hel]

theorem enumeratePoints_pairwise {L : Type} [Field L] [NumberField L]
    {inp : CurveInput} {β : L} (hqL : inp.1.2.Represents β)
    (cert : CanonCert) (ec : ElimCert) :
    (enumeratePoints inp cert ec).Pairwise (fun u v => polyScaledEq inp.1.2 u v = false) := by
  have hvalid : ∀ u ∈ (List.range inp.2.1).flatMap
      (chartPoints inp.1.1.2 inp.1.2 inp.2.2 cert ec inp.2.1),
      u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0 := by
    intro u hu
    obtain ⟨hlen, i, hi, hget⟩ := rawPoints_valid _ _ _ _ _ _ u hu
    refine ⟨by omega, [(1, 1)], ?_, by simp [Coeff.eval_cons, Coeff.eval_nil]⟩
    have hlt : i < u.length := hlen ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    rw [← hget]
    exact List.getElem_mem hlt
  exact (dedupProj_spec hqL _ hvalid).2.2

private def monVal_rb {K : Type} [Field K] (n : ℕ) (m : List ℕ) : MvPolynomial (Fin n) K :=
  (m.map fun i => if h : i < n then MvPolynomial.X ⟨i, h⟩ else 0).prod

private theorem polyVal_nil_rb {K : Type} [Field K] (α : K) (n : ℕ) :
    Poly.val ([] : Poly) α n = 0 := rfl

private theorem polyVal_cons_rb {K : Type} [Field K] (z : List ℕ × Coeff) (p : Poly) (α : K) (n : ℕ) :
    Poly.val (z :: p) α n = MvPolynomial.C (Coeff.eval z.2 α) * monVal_rb n z.1 + Poly.val p α n := rfl

private theorem polyVal_baseChange {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    {emb_KL q_L : Coeff} {α : K} {β : L}
    (hqL : q_L.Represents β) (hemb : Coeff.eval emb_KL β = algebraMap K L α)
    (F : Poly) (n : ℕ) :
    Poly.val (F.map fun z => (z.1, coeffSubst emb_KL q_L z.2)) β n =
      MvPolynomial.map (algebraMap K L) (F.val α n) := by
  induction F with
  | nil => simp [polyVal_nil_rb]
  | cons z zs ih =>
    rw [List.map_cons, polyVal_cons_rb, polyVal_cons_rb, map_add, map_mul,
      MvPolynomial.map_C, coeffSubst_eval hqL hemb z.2, ih]
    congr 2
    unfold monVal_rb
    induction z.1 with
    | nil => simp
    | cons j js ihjs =>
      simp only [List.map_cons, List.prod_cons, map_mul, ihjs]
      congr 1
      split_ifs <;> simp

theorem enumeratePoints_sound
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    {inp : CurveInput} {α : K} {β : L}
    (henc : inp.Encodes π hsm emb α β)
    (cert : CanonCert) (ec : ElimCert)
    {pt : List Coeff} (hpt : pt ∈ enumeratePoints inp cert ec) :
    pt.length = emb.n ∧
    (∃ c ∈ pt, Coeff.eval c β ≠ 0) ∧
    ∃ y : X.pt L, π.pt y = Sp.pt (algebraMap K L) ∧
      emb.Rep y (fun k => Coeff.eval (pt.getD k.val []) β) := by
  have hvalid : ∀ u ∈ (List.range inp.2.1).flatMap
      (chartPoints inp.1.1.2 inp.1.2 inp.2.2 cert ec inp.2.1),
      u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0 := by
    intro u hu
    obtain ⟨hlen, i, hi, hget⟩ := rawPoints_valid _ _ _ _ _ _ u hu
    refine ⟨by omega, [(1, 1)], ?_, by simp [Coeff.eval_cons, Coeff.eval_nil]⟩
    have hlt : i < u.length := hlen ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    rw [← hget]
    exact List.getElem_mem hlt
  have hmem_raw := (dedupProj_spec henc.hqL _ hvalid).1 pt hpt
  obtain ⟨hlen_n, i_nat, hi_lt_n, hgeti⟩ := rawPoints_valid _ _ _ _ _ _ pt hmem_raw
  have hne : emb.n = inp.2.1 := henc.hchart.n_eq
  have hlen : pt.length = emb.n := hlen_n.trans hne.symm
  let i : Fin emb.n := ⟨i_nat, hne ▸ hi_lt_n⟩
  let u : Fin emb.n → L := fun k => Coeff.eval (pt.getD k.val []) β
  have hui : u i = 1 := by
    simp only [u, i, hgeti, Coeff.eval_cons, Coeff.eval_nil, mul_zero, add_zero]
    simp
  have hu_nz : ∃ c ∈ pt, Coeff.eval c β ≠ 0 := by
    have hlt : i.val < pt.length := by omega
    refine ⟨[(1, 1)], ?_, by simp [Coeff.eval_cons, Coeff.eval_nil]⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hgeti
    rw [← hgeti]; exact List.getElem_mem hlt
  refine ⟨hlen, hu_nz, ?_⟩
  -- Extract `Fs` vanishing on `u`
  simp only [List.mem_flatMap, List.mem_range, chartPoints, List.mem_filter,
    List.all_eq_true] at hmem_raw
  rcases hmem_raw with ⟨i', _, _, hFs_L⟩
  have hFs_zero : ∀ F ∈ inp.2.2, MvPolynomial.eval₂ (algebraMap K L) u (F.val α emb.n) = 0 := by
    intro F hF
    let F_L : Poly := F.map fun z => (z.1, coeffSubst inp.1.1.2 inp.1.2 z.2)
    have hFL_mem : F_L ∈ baseChangeCurve inp.1.1.2 inp.1.2 inp.2.2 :=
      List.mem_map_of_mem hF
    have hcz := hFs_L F_L hFL_mem
    have hev : Coeff.eval (polyEvalAtPoint inp.1.2 F_L pt) β = 0 := by
      unfold polyEvalAtPoint
      rw [coeffMod_eval_eq henc.hqL]
      unfold polyEvalAtPoint at hcz
      exact (coeffIsZero_coeffMod_iff henc.hqL _).mp hcz
    rw [polyEvalAtPoint_eval henc.hqL F_L pt emb.n hlen] at hev
    have hpoly_eq : (F_L.val β emb.n) =
        MvPolynomial.map (algebraMap K L) (F.val α emb.n) :=
      polyVal_baseChange henc.hqL henc.hembKL F emb.n
    rw [hpoly_eq, MvPolynomial.eval_map] at hev
    exact hev
  -- Lift `(Sp.pt (algebraMap K L), u)` to `y : X.pt L`
  let φ_u0 : MvPolynomial (Fin emb.n) K →+* L := MvPolynomial.eval₂Hom (algebraMap K L) u
  let φ_u : MvPolynomial (Fin (emb.patch i).n) K →+* L := φ_u0
  have hker_le : RingHom.ker (emb.patch i).substitution ≤ RingHom.ker φ_u := by
    intro p hp
    rw [henc.hchart.ker_eq i] at hp
    have hle : Ideal.span ((fun g : Poly => g.val α emb.n) '' {g | g ∈ chartGens inp.1.1.1 emb.n i.val inp.2.2}) ≤
        RingHom.ker φ_u0 := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      simp only [chartGens, List.mem_cons, List.mem_map] at hg
      rcases hg with rfl | ⟨F, hF, rfl⟩
      · change φ_u0 ((polySub inp.1.1.1 emb.n (polyVar i.val) polyOne).val α emb.n) = 0
        change MvPolynomial.eval₂ (algebraMap K L) u
            ((polySub inp.1.1.1 emb.n (polyVar i.val) polyOne).val α emb.n) = 0
        rw [polySub_val henc.hqK emb.n (polyVar i.val) polyOne, polyVar_val α i.isLt, polyOne_val]
        simp [hui]
      · change MvPolynomial.eval₂ (algebraMap K L) u
            ((polyDehomogenize i.val F).val α emb.n) = 0
        rw [polyDehomogenize_val i.isLt]
        have hcomp : ((MvPolynomial.eval₂Hom (algebraMap K L) u).comp
            (MvPolynomial.aeval (fun j : Fin emb.n =>
              if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)).toRingHom) =
            MvPolynomial.eval₂Hom (algebraMap K L) u := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.C c)) =
              (MvPolynomial.eval₂Hom _ _) (MvPolynomial.C c)
            rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          · intro j
            change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.X j)) =
              (MvPolynomial.eval₂Hom _ _) (MvPolynomial.X j)
            rw [MvPolynomial.aeval_X]
            split_ifs with hj
            · have hji : j = i := Fin.ext hj
              rw [hji, map_one, MvPolynomial.eval₂Hom_X', hui]
            · rfl
        have hF0 := hFs_zero F hF
        change (MvPolynomial.eval₂Hom (algebraMap K L) u)
          ((MvPolynomial.aeval (fun j : Fin emb.n =>
            if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j))
              (F.val α emb.n)) = 0
        exact (congrArg (fun f : MvPolynomial (Fin emb.n) K →+* L => f (F.val α emb.n)) hcomp).trans hF0
    exact hle hp
  let φ_quot : MvPolynomial (Fin (emb.patch i).n) K ⧸ RingHom.ker (emb.patch i).substitution →+* L :=
    Ideal.Quotient.lift _ φ_u (fun _ ha => hker_le ha)
  let e_quot := RingHom.quotientKerEquivOfSurjective (emb.patch i).substitution_surjective
  let φ_B : Γ(X, (emb.patch i).U) →+* L := φ_quot.comp e_quot.symm.toRingHom
  have hφ_B : ∀ p, φ_B ((emb.patch i).substitution p) = φ_u p := fun p => by
    simp only [φ_B, RingHom.coe_comp, Function.comp_apply]
    have heq : e_quot.symm ((emb.patch i).substitution p) = Ideal.Quotient.mk _ p := by
      apply e_quot.injective; simp [e_quot]
    change φ_quot (e_quot.symm ((emb.patch i).substitution p)) = φ_u p
    rw [heq]; rfl
  let y_hom : Sp L ⟶ X :=
    Spec.map (CommRingCat.ofHom φ_B) ≫ (emb.patch i).aff.isoSpec.inv ≫ (emb.patch i).U.ι
  let y : X.pt L := ⟨y_hom⟩
  have hy_U : y.support ∈ (emb.patch i).U := by
    change y_hom.base (IsLocalRing.closedPoint L) ∈ (emb.patch i).U
    exact ((emb.patch i).aff.isoSpec.inv.base ((Spec.map (CommRingCat.ofHom φ_B)).base _)).2
  have hy_ev_fn : ∀ p : MvPolynomial (Fin (emb.patch i).n) K,
      y.eval ((emb.patch i).eval p) = φ_u p := fun p => by
    change y.evalOs ((emb.patch i).eval p y.support) = φ_u p
    rw [← (emb.patch i).corr_substitution p y.support hy_U]
    rw [evalOs_germOs_specMap_root (emb.patch i).aff φ_B ((emb.patch i).substitution p), hφ_B p]
  have hy_π : π.pt y = Sp.pt (algebraMap K L) := by
    apply Sp.ptEquiv.injective
    change (π.pt y).toRingHom = (Sp.pt (algebraMap K L)).toRingHom
    ext c
    have hev := (emb.patch i).chart.eval_ev y (MvPolynomial.C c)
    rw [MvPolynomial.eval₂_C] at hev
    rw [← hev, Sp.toRingHom_pt]
    exact (hy_ev_fn (MvPolynomial.C c)).trans (MvPolynomial.eval₂_C _ _ _)
  have hy_ev : (emb.patch i).ev y = u := by
    funext k
    have hk := hy_ev_fn (MvPolynomial.X k)
    have hX : φ_u (MvPolynomial.X k) = u k := MvPolynomial.eval₂Hom_X' _ _ _
    have hev_k : (emb.patch i).ev y k = y.eval ((emb.patch i).eval (MvPolynomial.X k)) := by
      rw [(emb.patch i).chart.eval_ev y (MvPolynomial.X k), MvPolynomial.eval₂_X]
    rw [hev_k, hk, hX]
  refine ⟨y, hy_π, ?_⟩
  change emb.Rep y u
  rw [← hy_ev]
  exact (emb.patch_iff.mp ⟨hy_U, rfl⟩).1

theorem enumeratePoints_complete
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ sp K) [IsProper π] [GeometricallyIntegral π]
    (hsm : SmoothN π 1) (emb : ProjectiveEmbedding π)
    {inp : CurveInput} {α : K} {β : L}
    (henc : inp.Encodes π hsm emb α β)
    {cert : CanonCert} (hcert : checkCanonCert inp.1.1.1 inp.2.1 inp.2.2 cert = true)
    {cut : Cut} {Z : Set X}
    (hcut_sound : ∀ (y : X.pt L), π.pt y = Sp.pt (algebraMap K L) → y.support ∉ Z →
      ∀ (i : Fin emb.n) (oc : OpenCert),
        oc ∈ (cert.2.1.getD i.val ((0, []), [])).2 →
        y.support ∈ (emb.patch i).U →
        y.eval ((emb.patch i).eval (oc.1.1.val α (emb.patch i).n)) ≠ 0 →
        y.eval ((emb.patch i).eval (oc.2.2.1.1.val α (emb.patch i).n)) = 0)
    (hZ_cuts : emb.Cuts Z [cut.homogeneous.val α emb.n])
    {ec : ElimCert} (hec : checkElimCert inp.1.1.1 inp.2.1 inp.2.2 cut ec = true)
    (y : X.pt L) (hπ : π.pt y = Sp.pt (algebraMap K L)) :
    ∃ pt ∈ enumeratePoints inp cert ec,
      emb.Rep y (fun k => Coeff.eval (pt.getD k.val []) β) := by
  have hne : emb.n = inp.2.1 := henc.hchart.n_eq
  obtain ⟨p_cov, hp_cov, hy_U⟩ := emb.patches_cover y.support
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp_cov
  let v : Fin emb.n → L := (emb.patch i).ev y
  have hv_rep : emb.Rep y v := (emb.patch_iff.mp ⟨hy_U, rfl⟩).1
  have hvi : v i = 1 := emb.patch_ev_self hy_U
  have hgs_zero : ∀ p ∈ chartGens inp.1.1.1 inp.2.1 i.val inp.2.2,
      y.eval ((emb.patch i).eval (p.val α (emb.patch i).n)) = 0 := by
    intro p hp
    have hker : p.val α (emb.patch i).n ∈ RingHom.ker (emb.patch i).substitution := by
      rw [henc.hchart.ker_eq i]
      rw [← hne] at hp
      exact Ideal.subset_span ⟨p, hp, rfl⟩
    change y.evalOs ((emb.patch i).eval (p.val α (emb.patch i).n) y.support) = 0
    rw [← (emb.patch i).corr_substitution _ y.support hy_U, RingHom.mem_ker.mp hker, map_zero, map_zero]
  have hcand : ∀ k : Fin emb.n, ∃ c_k ∈ candCoords inp.1.2 cert ec i.val k.val, Coeff.eval c_k β = v k := by
    intro k
    have hk_lt : k.val < inp.2.1 := hne ▸ k.isLt
    have hi_lt : i.val < inp.2.1 := hne ▸ i.isLt
    by_cases hyZ : y.support ∈ Z
    · have hcut_eval : y.eval ((emb.patch i).eval ((cutPolyAt cut i.val).val α (emb.patch i).n)) = 0 := by
        rw [(emb.patch i).chart.eval_ev y _, hπ, Sp.toRingHom_pt]
        have hZ_0 : MvPolynomial.eval₂ (algebraMap K L) v (cut.homogeneous.val α emb.n) = 0 := by
          have hmem := (hZ_cuts.2 y v hv_rep).mp hyZ (cut.homogeneous.val α emb.n) (by simp)
          rw [hπ, Sp.toRingHom_pt] at hmem
          exact hmem
        change MvPolynomial.eval₂ (algebraMap K L) ((emb.patch i).chart.ev y)
          ((cutPolyAt cut i.val).val α emb.n) = 0
        rw [cutPolyAt, polyDehomogenize_val i.isLt]
        have hcomp : ((MvPolynomial.eval₂Hom (algebraMap K L) v).comp
            (MvPolynomial.aeval (fun j : Fin emb.n =>
              if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)).toRingHom) =
            MvPolynomial.eval₂Hom (algebraMap K L) v := by
          apply MvPolynomial.ringHom_ext
          · intro c
            change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.C c)) =
              (MvPolynomial.eval₂Hom _ _) (MvPolynomial.C c)
            rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          · intro j
            change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.X j)) =
              (MvPolynomial.eval₂Hom _ _) (MvPolynomial.X j)
            rw [MvPolynomial.aeval_X]
            split_ifs with hj
            · have hji : j = i := Fin.ext hj
              rw [hji, map_one, MvPolynomial.eval₂Hom_X', hvi]
            · rfl
        change (MvPolynomial.eval₂Hom (algebraMap K L) v)
          ((MvPolynomial.aeval (fun j : Fin emb.n =>
            if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j))
              (cut.homogeneous.val α emb.n)) = 0
        exact (congrArg (fun f : MvPolynomial (Fin emb.n) K →+* L => f (cut.homogeneous.val α emb.n)) hcomp).trans hZ_0
      have hec' := hec
      simp only [checkElimCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true'] at hec'
      let ew := ((ec.getD i.val []).getD k.val ([], (0, [])))
      have hew_nz : coeffIsZero ew.1 = false := (hec'.2 i.val hi_lt).2 k.val hk_lt |>.1
      have hew_mem : checkIdealMem inp.1.1.1 inp.2.1
          (chartGens inp.1.1.1 inp.2.1 i.val inp.2.2 ++ [cutPolyAt cut i.val])
          (univarToPoly k.val ew.1) ew.2 = true := (hec'.2 i.val hi_lt).2 k.val hk_lt |>.2
      have hroot := univar_root_of_idealMem henc.hqK π emb i hne hk_lt hew_mem y hπ hy_U
        (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact hgs_zero p hp
          · rcases List.mem_singleton.mp hp with rfl; exact hcut_eval)
      obtain ⟨c_k, hc_mem, hc_ev⟩ := univarRootsInL_complete henc.hqL hew_nz hroot
      refine ⟨c_k, ?_, hc_ev⟩
      simp only [candCoords, collectChartPolys, List.mem_flatMap, List.mem_cons]
      exact ⟨ew.1, Or.inl rfl, hc_mem⟩
    · obtain ⟨oc, hoc_mem, hq_ne⟩ :=
        exists_openCert_nonzero_at_pt henc.hqK π emb henc.hchart hcert i y hπ hy_U
      have hs0_zero := hcut_sound y hπ hyZ i oc hoc_mem hy_U hq_ne
      have hcert' := hcert
      simp only [checkCanonCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hcert'
      have hoc_ok := (hcert'.2 i.val hi_lt).1.2 oc hoc_mem
      simp only [checkOpenCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true'] at hoc_ok
      let ew := oc.2.2.1.2.getD k.val ([], (0, []))
      have hew_nz : coeffIsZero ew.1 = false := (hoc_ok.1.1.1.1.2 k.val hk_lt).1
      have hew_mem : checkIdealMem inp.1.1.1 inp.2.1
          (chartGens inp.1.1.1 inp.2.1 i.val inp.2.2 ++ [oc.2.2.1.1])
          (univarToPoly k.val ew.1) ew.2 = true := (hoc_ok.1.1.1.1.2 k.val hk_lt).2
      have hroot := univar_root_of_idealMem henc.hqK π emb i hne hk_lt hew_mem y hπ hy_U
        (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact hgs_zero p hp
          · rcases List.mem_singleton.mp hp with rfl; exact hs0_zero)
      obtain ⟨c_k, hc_mem, hc_ev⟩ := univarRootsInL_complete henc.hqL hew_nz hroot
      refine ⟨c_k, ?_, hc_ev⟩
      simp only [candCoords, collectChartPolys, List.mem_flatMap, List.mem_cons, List.mem_map]
      exact ⟨ew.1, Or.inr ⟨oc, hoc_mem, rfl⟩, hc_mem⟩
  choose c hc using hcand
  let pt_raw : List Coeff := List.ofFn fun k : Fin emb.n => if k = i then [(1, 1)] else c k
  have hpt_eval : ∀ k : Fin emb.n, Coeff.eval (pt_raw.getD k.val []) β = v k := by
    intro k
    simp only [pt_raw, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
      Option.getD_some]
    split_ifs with hki
    · have hki' : k = i := Fin.ext (congrArg Fin.val hki)
      rw [hki', hvi]; simp [Coeff.eval_cons, Coeff.eval_nil]
    · exact (hc k).2
  have hpt_raw_mem : pt_raw ∈ (List.range inp.2.1).flatMap
      (chartPoints inp.1.1.2 inp.1.2 inp.2.2 cert ec inp.2.1) := by
    simp only [List.mem_flatMap, List.mem_range, chartPoints, List.mem_filter, List.all_eq_true]
    refine ⟨i.val, hne ▸ i.isLt, mem_listProd_iff.mpr ?_, fun F_L hFL => ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp [pt_raw, hne], fun k hk1 hk2 => ?_⟩
      simp only [pt_raw, List.get_eq_getElem, List.getElem_ofFn, List.getElem_map, List.getElem_range]
      by_cases hki : k = i.val
      · simp [hki]
      · have hkfin : (⟨k, by simpa [pt_raw] using hk1⟩ : Fin emb.n) ≠ i := fun h => hki (congrArg Fin.val h)
        simp [hki, hkfin]
        exact (hc ⟨k, by simpa [pt_raw] using hk1⟩).1
    · rcases List.mem_map.mp hFL with ⟨F, hF, rfl⟩
      unfold polyEvalAtPoint
      rw [coeffIsZero_coeffMod_iff henc.hqL, ← coeffMod_eval_eq henc.hqL]
      change Coeff.eval (polyEvalAtPoint inp.1.2
        (F.map fun z => (z.1, coeffSubst inp.1.1.2 inp.1.2 z.2)) pt_raw) β = 0
      rw [polyEvalAtPoint_eval henc.hqL _ pt_raw emb.n (by simp [pt_raw])]
      have hpoly_eq : Poly.val (F.map fun z => (z.1, coeffSubst inp.1.1.2 inp.1.2 z.2)) β emb.n =
          MvPolynomial.map (algebraMap K L) (F.val α emb.n) :=
        polyVal_baseChange henc.hqL henc.hembKL F emb.n
      rw [hpoly_eq, MvPolynomial.eval_map]
      have hev_eq : (fun k : Fin emb.n => Coeff.eval (pt_raw.getD k.val []) β) = v :=
        funext hpt_eval
      rw [hev_eq]
      have hpd_mem : polyDehomogenize i.val F ∈ chartGens inp.1.1.1 inp.2.1 i.val inp.2.2 := by
        simp only [chartGens, List.mem_cons, List.mem_map]
        exact Or.inr ⟨F, hF, rfl⟩
      have hpd_zero := hgs_zero (polyDehomogenize i.val F) hpd_mem
      rw [(emb.patch i).chart.eval_ev y _, hπ, Sp.toRingHom_pt] at hpd_zero
      have hcomp : ((MvPolynomial.eval₂Hom (algebraMap K L) v).comp
          (MvPolynomial.aeval (fun j : Fin emb.n =>
            if j.val = i.val then (1 : MvPolynomial (Fin emb.n) K) else MvPolynomial.X j)).toRingHom) =
          MvPolynomial.eval₂Hom (algebraMap K L) v := by
        apply MvPolynomial.ringHom_ext
        · intro c
          change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.C c)) =
            (MvPolynomial.eval₂Hom _ _) (MvPolynomial.C c)
          rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        · intro j
          change (MvPolynomial.eval₂Hom _ _) ((MvPolynomial.aeval _) (MvPolynomial.X j)) =
            (MvPolynomial.eval₂Hom _ _) (MvPolynomial.X j)
          rw [MvPolynomial.aeval_X]
          split_ifs with hj
          · have hji : j = i := Fin.ext hj
            rw [hji, map_one, MvPolynomial.eval₂Hom_X', hvi]
          · rfl
      have hpd_val : MvPolynomial.eval₂ (algebraMap K L) v
          ((polyDehomogenize i.val F).val α (emb.patch i).n) =
          MvPolynomial.eval₂ (algebraMap K L) v (F.val α emb.n) := by
        change (MvPolynomial.eval₂Hom (algebraMap K L) v) ((polyDehomogenize i.val F).val α emb.n) = _
        rw [polyDehomogenize_val i.isLt]
        exact congrArg (fun f : MvPolynomial (Fin emb.n) K →+* L => f (F.val α emb.n)) hcomp
      rw [← hpd_val]
      exact hpd_zero
  have hvalid : ∀ u ∈ (List.range inp.2.1).flatMap
      (chartPoints inp.1.1.2 inp.1.2 inp.2.2 cert ec inp.2.1),
      u.length > 0 ∧ ∃ c ∈ u, Coeff.eval c β ≠ 0 := by
    intro u hu
    obtain ⟨hlen, j, hj, hget⟩ := rawPoints_valid _ _ _ _ _ _ u hu
    refine ⟨by omega, [(1, 1)], ?_, by simp [Coeff.eval_cons, Coeff.eval_nil]⟩
    have hlt : j < u.length := hlen ▸ hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hget
    rw [← hget]; exact List.getElem_mem hlt
  obtain ⟨pt, hpt_mem, hpt_eq⟩ := (dedupProj_spec henc.hqL _ hvalid).2.1 pt_raw hpt_raw_mem
  rw [polyScaledEq_iff henc.hqL] at hpt_eq
  rcases hpt_eq with ⟨hlen_eq, _, _, s, hs, hcoord⟩
  refine ⟨pt, hpt_mem, ?_⟩
  have hv_sc : (fun k : Fin emb.n => Coeff.eval (pt.getD k.val []) β) =
      (Units.mk0 s⁻¹ (inv_ne_zero hs)) • v := by
    funext k
    have hk_lt : k.val < pt_raw.length := by rw [List.length_ofFn]; exact k.isLt
    have h := hcoord k.val hk_lt
    rw [hpt_eval k] at h
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mk0]
    rw [h, inv_mul_cancel_left₀ hs]
  rw [hv_sc]
  exact hv_rep.unit_smul _

theorem projectiveHeight_le_maxPointHeightBound
    {L : Type} [Field L] [NumberField L]
    {q_L : Coeff} {β : L} (hqL : q_L.Represents β)
    {n : ℕ} {pts : List (List Coeff)} {pt : List Coeff} (hpt : pt ∈ pts)
    (_hnz : ∃ c ∈ pt, Coeff.eval c β ≠ 0) :
    projectiveHeight (fun k : Fin n => Coeff.eval (pt.getD k.val []) β) ≤
      (maxPointHeightBound q_L pts : ℝ) := by
  have hle_max : ptHeightBound q_L pt ≤ maxPointHeightBound q_L pts := by
    have hfold : ∀ (xs : List (List Coeff)) (acc : ℕ),
        acc ≤ xs.foldl (fun a p => max a (ptHeightBound q_L p)) acc ∧
        ∀ p ∈ xs, ptHeightBound q_L p ≤ xs.foldl (fun a p => max a (ptHeightBound q_L p)) acc := by
      intro xs
      induction xs with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        rw [List.foldl_cons]
        have h1 := (ih (max acc (ptHeightBound q_L x))).1
        have h2 := (ih (max acc (ptHeightBound q_L x))).2
        refine ⟨le_trans (le_max_left _ _) h1, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_trans (le_max_right _ _) h1
        · exact h2 p hp'
    exact (hfold pts 0).2 pt hpt
  refine le_trans (b := (ptHeightBound q_L pt : ℝ)) ?_ (Nat.cast_le.mpr hle_max)
  -- Apply `projectiveHeight_le_affineHeight` + `affineHeight_le_of_denom`
  let D_pt := pt.foldl (fun acc c => acc * coeffDenom c) 1
  let S_pt := pt.foldl (fun acc c => acc + coeffAbsSum c) 0
  let maxLen := pt.foldl (fun acc c => max acc c.length) 0
  let D_full := D_pt * (coeffDenom q_L) ^ maxLen
  have hD_pt_pos : 1 ≤ D_pt := by
    have hfold : ∀ (xs : List Coeff) (acc : ℕ), 1 ≤ acc → 1 ≤ xs.foldl (fun a c => a * coeffDenom c) acc := by
      intro xs; induction xs with
      | nil => intro acc h; exact h
      | cons c cs ih =>
        intro acc h; rw [List.foldl_cons]
        exact ih _ (Nat.mul_pos h (coeffDenom_pos c))
    exact hfold pt 1 le_rfl
  have hD_full_pos : 1 ≤ D_full :=
    Nat.mul_pos hD_pt_pos (Nat.one_le_pow _ _ (coeffDenom_pos q_L))
  have hD_full_ne : (D_full : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD_full_int : IsIntegral ℤ (D_full : L) := isIntegral_natCast _
  have hD_dvd : ∀ c ∈ pt, coeffDenom c ∣ D_pt := by
    have hfold : ∀ (xs : List Coeff) (acc : ℕ),
        acc ∣ xs.foldl (fun a c => a * coeffDenom c) acc ∧
        ∀ c ∈ xs, coeffDenom c ∣ xs.foldl (fun a c => a * coeffDenom c) acc := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons c cs ih =>
        intro acc; rw [List.foldl_cons]
        refine ⟨dvd_trans (dvd_mul_right _ _) (ih _).1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact dvd_trans (dvd_mul_left _ _) (ih _).1
        · exact (ih _).2 x hx'
    exact (hfold pt 1).2
  have hS_le : ∀ c ∈ pt, coeffAbsSum c ≤ S_pt := by
    have hfold : ∀ (xs : List Coeff) (acc : ℕ),
        acc ≤ xs.foldl (fun a c => a + coeffAbsSum c) acc ∧
        ∀ c ∈ xs, coeffAbsSum c ≤ xs.foldl (fun a c => a + coeffAbsSum c) acc := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons c cs ih =>
        intro acc; rw [List.foldl_cons]
        refine ⟨le_trans (Nat.le_add_right _ _) (ih _).1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (Nat.le_add_left _ _) (ih _).1
        · exact (ih _).2 x hx'
    exact (hfold pt 0).2
  have hlen_le : ∀ c ∈ pt, c.length ≤ maxLen := by
    have hfold : ∀ (xs : List Coeff) (acc : ℕ),
        acc ≤ xs.foldl (fun a c => max a c.length) acc ∧
        ∀ c ∈ xs, c.length ≤ xs.foldl (fun a c => max a c.length) acc := by
      intro xs; induction xs with
      | nil => intro acc; simp
      | cons c cs ih =>
        intro acc; rw [List.foldl_cons]
        refine ⟨le_trans (le_max_left _ _) (ih _).1, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) (ih _).1
        · exact (ih _).2 x hx'
    exact (hfold pt 0).2
  refine (projectiveHeight_le_affineHeight _).trans ?_
  refine affineHeight_le_of_denom (Set.finite_range _) (Nat.cast_nonneg _) hD_full_ne hD_full_int ?_ ?_ ?_
  · intro σ
    rw [map_natCast, Complex.norm_natCast]
    have hle : (D_full : ℝ) ≤ (ptHeightBound q_L pt : ℝ) := by
      have hD_eq : ptHeightBound q_L pt = D_full * (S_pt + 1) * (cauchyBound q_L) ^ maxLen + 1 := rfl
      rw [hD_eq]
      exact_mod_cast (by
        have hmul1 : D_full ≤ D_full * (S_pt + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hmul2 : D_full * (S_pt + 1) ≤ D_full * (S_pt + 1) * (cauchyBound q_L) ^ maxLen :=
          Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (cauchyBound_pos q_L))
        omega : D_full ≤ D_full * (S_pt + 1) * (cauchyBound q_L) ^ maxLen + 1)
    exact hle.trans (by linarith [Real.add_one_le_exp (ptHeightBound q_L pt : ℝ)])
  · intro k
    by_cases hk : k.val < pt.length
    · have hmem : pt.getD k.val [] ∈ pt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk
      -- Show `(D_full : L) * Coeff.eval c β` is `IsIntegral ℤ`
      let c := pt.getD k.val []
      obtain ⟨m_d, hm_d⟩ := hD_dvd c hmem
      have hc_int : IsIntegral ℤ ((D_full : L) * Coeff.eval c β) := by
        have hθ := isIntegral_coeffDenom_mul hqL
        have haux : ∀ (xs : Coeff) (M : ℕ), xs.length ≤ maxLen → (coeffDenom xs ∣ M) →
            IsIntegral ℤ ((M : L) * (coeffDenom q_L : L) ^ maxLen * Coeff.eval xs β) := by
          intro xs M hxs hM
          -- Express `Coeff.eval xs β` as sum over `j < xs.length`
          have hexpr : (M : L) * (coeffDenom q_L : L) ^ maxLen * Coeff.eval xs β =
              ∑ j : Fin xs.length, ((M : L) * (RatCode.val (xs[j]) : L) * (coeffDenom q_L : L) ^ (maxLen - j.val)) *
                ((coeffDenom q_L : L) * β) ^ j.val := by
            have hsum_xs : Coeff.eval xs β = ∑ j : Fin xs.length, (RatCode.val (xs[j]) : L) * β ^ j.val := by
              clear hxs hM
              induction xs with
              | nil => simp [Coeff.eval_nil]
              | cons r rs ih =>
                rw [Coeff.eval_cons, ih]
                simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
                  Fin.val_succ, ratCode_val_cast]
                congr 1
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _
                simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
                rw [pow_succ']; ring
            rw [hsum_xs, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            have hj_le : j.val ≤ maxLen := le_trans j.isLt.le hxs
            rw [mul_pow, show (coeffDenom q_L : L) ^ maxLen =
                (coeffDenom q_L : L) ^ (maxLen - j.val) * (coeffDenom q_L : L) ^ j.val from by
              rw [← pow_add, Nat.sub_add_cancel hj_le]]
            ring
          rw [hexpr]
          refine IsIntegral.sum _ fun j _ => ?_
          refine IsIntegral.mul ?_ (hθ.pow j.val)
          refine IsIntegral.mul ?_ ((isIntegral_natCast _).pow _)
          obtain ⟨z, hz⟩ := coeffDenom_int_mul (List.getElem_mem j.isLt)
          obtain ⟨q₀, hq₀⟩ := hM
          have hzq : ((q₀ : L) * (z : L)) = (M : L) * (RatCode.val (xs[j]) : L) := by
            have h1 := congrArg (algebraMap ℚ L) hz
            simp only [map_intCast, map_mul, map_natCast] at h1
            change (z : L) = (RatCode.val (xs[j]) : L) * (coeffDenom xs : L) at h1
            rw [hq₀]; push_cast; rw [h1]; ring
          rw [← hzq]
          exact (isIntegral_natCast _).mul (isIntegral_intCast _)
        simpa [D_full, mul_assoc] using haux c D_pt (hlen_le c hmem) (hD_dvd c hmem)
      exact hc_int
    · have hnone : pt[k.val]? = none := List.getElem?_eq_none (not_lt.mp hk)
      rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none, Coeff.eval_nil, mul_zero]
      exact isIntegral_zero
  · intro σ k
    by_cases hk : k.val < pt.length
    · have hmem : pt.getD k.val [] ∈ pt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        exact List.getElem_mem hk
      let c := pt.getD k.val []
      have hnorm : ‖σ ((D_full : L) * Coeff.eval c β)‖ ≤ (ptHeightBound q_L pt : ℝ) := by
        rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
        have hce : ‖σ (Coeff.eval c β)‖ ≤ (coeffAbsSum c : ℝ) * (cauchyBound q_L : ℝ) ^ c.length := by
          clear hmem hk
          induction c with
          | nil => simp [Coeff.eval_nil]
          | cons r rs ih =>
            rw [Coeff.eval_cons, ← ratCode_val_cast r, map_add, map_mul]
            have hq0 : σ (RatCode.val r : L) = (RatCode.val r : ℂ) := by
              rw [ratCode_val_cast, map_div₀, map_intCast, map_natCast, ← ratCode_val_cast]
            calc ‖σ (RatCode.val r : L) + σ β * σ (Coeff.eval rs β)‖
                ≤ ‖σ (RatCode.val r : L)‖ + ‖σ β‖ * ‖σ (Coeff.eval rs β)‖ :=
                  (norm_add_le _ _).trans (by rw [norm_mul])
              _ ≤ (r.1.natAbs : ℝ) + (cauchyBound q_L : ℝ) *
                    ((coeffAbsSum rs : ℝ) * (cauchyBound q_L : ℝ) ^ rs.length) := by
                  gcongr
                  · rw [hq0]; exact norm_ratCode_le_natAbs r
                  · have hb := abs_embedding_le_cauchyBound hqL σ
                    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hb
                    have h1 : (1 : ℝ) ≤ (coeffDenom q_L : ℝ) := by exact_mod_cast coeffDenom_pos q_L
                    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) h1) hb
              _ ≤ ((r.1.natAbs + coeffAbsSum rs : ℕ) : ℝ) * (cauchyBound q_L : ℝ) ^ (rs.length + 1) := by
                  have hcb1 : (1 : ℝ) ≤ (cauchyBound q_L : ℝ) := by exact_mod_cast cauchyBound_pos q_L
                  have hpow1 : (1 : ℝ) ≤ (cauchyBound q_L : ℝ) ^ rs.length :=
                    one_le_pow₀ hcb1
                  have hpow2 : (1 : ℝ) ≤ (cauchyBound q_L : ℝ) * (cauchyBound q_L : ℝ) ^ rs.length := by
                    nlinarith
                  push_cast
                  rw [pow_succ']
                  nlinarith [Nat.cast_nonneg (α := ℝ) r.1.natAbs,
                    Nat.cast_nonneg (α := ℝ) (coeffAbsSum rs), hpow2]
        have h1 : (coeffAbsSum c : ℝ) ≤ (S_pt : ℝ) + 1 := by
          have := hS_le c hmem; exact_mod_cast (by omega : coeffAbsSum c ≤ S_pt + 1)
        have h2 : (cauchyBound q_L : ℝ) ^ c.length ≤ (cauchyBound q_L : ℝ) ^ maxLen :=
          pow_le_pow_right₀ (by exact_mod_cast cauchyBound_pos q_L) (hlen_le c hmem)
        calc (D_full : ℝ) * ‖σ (Coeff.eval c β)‖
            ≤ (D_full : ℝ) * ((coeffAbsSum c : ℝ) * (cauchyBound q_L : ℝ) ^ c.length) :=
              mul_le_mul_of_nonneg_left hce (Nat.cast_nonneg _)
          _ ≤ (D_full : ℝ) * (((S_pt : ℝ) + 1) * (cauchyBound q_L : ℝ) ^ maxLen) := by
              gcongr
          _ ≤ (ptHeightBound q_L pt : ℝ) := by
              unfold ptHeightBound
              dsimp only [D_full, D_pt, S_pt, maxLen]
              push_cast; linarith
      exact hnorm.trans (by linarith [Real.add_one_le_exp (ptHeightBound q_L pt : ℝ)])
    · have hnone : pt[k.val]? = none := List.getElem?_eq_none (not_lt.mp hk)
      rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none, Coeff.eval_nil, mul_zero, map_zero,
        norm_zero]
      positivity

end JSP1049
