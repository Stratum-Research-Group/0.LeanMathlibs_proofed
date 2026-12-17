import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.HenselianHullOverNormalBase
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions

universe u

namespace Foliation.CodimOne.CurvesInputs
open Curves.Local.Derivations

section G1

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]

theorem isAlgebraic_of_intermediateField_le {E E' : IntermediateField k Ω} (h : E ≤ E') {x : Ω}
    (hx : IsAlgebraic E x) : IsAlgebraic E' x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  refine ⟨p.map (IntermediateField.inclusion h).toRingHom, ?_, ?_⟩
  · exact (Polynomial.map_ne_zero_iff (IntermediateField.inclusion h).toRingHom.injective).mpr hp0
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap E' Ω).comp (IntermediateField.inclusion h).toRingHom = algebraMap E Ω := by
      ext; rfl
    rw [hc]; exact hpx

def derivationStableSubfield (E : IntermediateField k Ω) (δ : Derivation k E Ω) : IntermediateField k Ω where
  carrier := {x | ∃ h : x ∈ E, δ ⟨x, h⟩ ∈ E}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨E.mul_mem ha hb, ?_⟩
    have e : (⟨a * b, E.mul_mem ha hb⟩ : E) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, Derivation.leibniz]
    simp only [Algebra.smul_def]
    exact E.add_mem (E.mul_mem ha hb') (E.mul_mem hb ha')
  one_mem' := ⟨E.one_mem, by
    have e : (⟨1, E.one_mem⟩ : E) = 1 := rfl
    rw [e, Derivation.map_one_eq_zero]; exact E.zero_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨E.add_mem ha hb, ?_⟩
    have e : (⟨a + b, E.add_mem ha hb⟩ : E) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [e, map_add]; exact E.add_mem ha' hb'
  zero_mem' := ⟨E.zero_mem, by
    have e : (⟨0, E.zero_mem⟩ : E) = 0 := rfl
    rw [e, map_zero]; exact E.zero_mem⟩
  algebraMap_mem' := fun c => ⟨E.algebraMap_mem c, by
    have e : (⟨algebraMap k Ω c, E.algebraMap_mem c⟩ : E) = algebraMap k E c := rfl
    rw [e, Derivation.map_algebraMap]; exact E.zero_mem⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨E.inv_mem ha, ?_⟩
    have e : (⟨a⁻¹, E.inv_mem ha⟩ : E) = (⟨a, ha⟩ : E)⁻¹ := rfl
    rw [e, Derivation.leibniz_inv]
    simp only [Algebra.smul_def]
    exact E.mul_mem (-(⟨a, ha⟩ : E)⁻¹ ^ 2).2 ha'

theorem exists_derivation_codRestrict_of_algebraic_adjoin
    (E : IntermediateField k Ω) (T : Set Ω) (hTE : T ⊆ E)
    (halg : ∀ a ∈ E, IsAlgebraic (IntermediateField.adjoin k T) a)
    (δ : Derivation k E Ω) (hδ : ∀ a : E, (a : Ω) ∈ T → δ a ∈ E) :
    ∃ Θ : Derivation k E E, ∀ a, (Θ a : Ω) = δ a := by
  set M := derivationStableSubfield E δ with hMdef
  have hME : M ≤ E := fun x hx => hx.1
  have hTM : IntermediateField.adjoin k T ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨hTE hx, hδ ⟨x, hTE hx⟩ hx⟩
  let iME : Algebra M E := (IntermediateField.inclusion hME).toRingHom.toAlgebra
  have : IsScalarTower k M E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower M E Ω := .of_algebraMap_eq fun _ => rfl
  have : CharZero M := (algebraMap M Ω).charZero
  have : CharZero E := (algebraMap E Ω).charZero
  have hAlgME : ∀ a : E, IsAlgebraic M a := fun a => by
    have h1 : IsAlgebraic M (a : Ω) := isAlgebraic_of_intermediateField_le hTM (halg a a.2)
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom M E Ω) (algebraMap E Ω).injective).1 h1
  have : Algebra.IsAlgebraic M E := ⟨hAlgME⟩
  have : Algebra.IsSeparable M E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale M E := Algebra.FormallyEtale.of_isSeparable _ _

  let D0 : Derivation k M E := Derivation.mk'
    { toFun := fun x => ⟨δ ⟨x, hME x.2⟩, x.2.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        have e : (⟨((a + b : M) : Ω), hME (a + b).2⟩ : E) = ⟨a, hME a.2⟩ + ⟨b, hME b.2⟩ := rfl
        simp only [e, map_add]; rfl
      map_smul' := fun c a => by
        apply Subtype.ext
        have e : (⟨((c • a : M) : Ω), hME (c • a).2⟩ : E) = c • (⟨a, hME a.2⟩ : E) := rfl
        simp only [e, δ.map_smul]; rfl }
    (fun a b => by
      apply Subtype.ext
      have e : (⟨((a * b : M) : Ω), hME (a * b).2⟩ : E) = ⟨a, hME a.2⟩ * ⟨b, hME b.2⟩ := rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk, e, Derivation.leibniz, Algebra.smul_def]
      rfl)
  obtain ⟨Θ, hΘ⟩ := Curves.Local.ThickTowers.exists_derivation_extend_of_formallyEtale (R := k) (S := M) (T := E) (M := E) D0
  refine ⟨Θ, fun a => ?_⟩

  let Θ' : Derivation k E Ω := (Algebra.linearMap E Ω).compDer Θ
  have hkill : ∀ c : M, (Θ' - δ) (algebraMap M E c) = 0 := fun c => by
    have h1 := congrArg (fun d : Derivation k M E => ((d c : E) : Ω)) hΘ
    simp only [Derivation.compAlgebraMap_apply] at h1
    simp only [Derivation.coe_sub, Pi.sub_apply, Θ', Derivation.coe_comp, LinearMap.coe_comp,
      Function.comp_apply, Algebra.linearMap_apply]
    rw [sub_eq_zero]
    exact h1
  have := Curves.Local.ThickTowers.derivation_eq_zero_of_isAlgebraic_of_kills_field (E := M) (Θ' - δ) hkill (hAlgME a)
  rw [Derivation.coe_sub, Pi.sub_apply, sub_eq_zero] at this
  exact this

end G1

section G2

open Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_natCast_le_one' (n : ℕ) : ‖(n : Ω)‖ ≤ 1 :=
  (isUltrametricDist_iff_forall_norm_natCast_le_one.1 inferInstance) n

theorem norm_eval_le_one' (P : Polynomial Ω) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {x : Ω} (hx : ‖x‖ ≤ 1) :
    ‖P.eval x‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hc i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_derivative_eval_eq_one (G : Polynomial Ω) (hc : ∀ i, ‖G.coeff i‖ ≤ 1) (h1 : ‖G.coeff 1‖ = 1)
    {η : Ω} (hη : ‖η‖ < 1) : ‖(derivative G).eval η‖ = 1 := by
  set H := derivative G with hHdef
  have hH : H.eval η = H.coeff 0 + η * (divX H).eval η := by
    conv_lhs => rw [← divX_mul_X_add H]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    ring
  have hH0 : H.coeff 0 = G.coeff 1 := by simp [hHdef, coeff_derivative]
  have hHc : ∀ i, ‖(divX H).coeff i‖ ≤ 1 := fun i => by
    rw [coeff_divX, hHdef, coeff_derivative, norm_mul]
    refine mul_le_one₀ (hc _) (norm_nonneg _) ?_
    have := norm_natCast_le_one' (Ω := Ω) (i + 1 + 1)
    push_cast at this ⊢
    exact this
  have hsmall : ‖η * (divX H).eval η‖ < 1 := by
    rw [norm_mul]
    calc ‖η‖ * ‖(divX H).eval η‖ ≤ ‖η‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_eval_le_one' _ hHc hη.le) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hη
  rw [hH, hH0, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hsmall.ne'), h1]
  exact max_eq_left hsmall.le

theorem evDerivation_eval_polynomial (A : Subalgebra k Ω) (ev δ : Ω → Ω)
    (hev : ∀ a ∈ A, ∀ b ∈ A, ev (a + b) = ev a + ev b ∧ ev (a * b) = ev a * ev b) (hev1 : ev 1 = 1)
    (hδ : ∀ a ∈ A, ∀ b ∈ A, δ (a + b) = δ a + δ b ∧ δ (a * b) = ev a * δ b + ev b * δ a)
    (hδ1 : δ 1 = 0)
    (F : Polynomial Ω) (hF : ∀ i, F.coeff i ∈ A) (hFδ : ∀ i, δ (F.coeff i) = 0) {x : Ω} (hx : x ∈ A) :
    δ (F.eval x) = ev ((derivative F).eval x) * δ x := by
  have hev0 : ev 0 = 0 := by
    have h := (hev 0 A.zero_mem 0 A.zero_mem).1
    simp only [add_zero] at h
    linear_combination -h
  have hδ0 : δ 0 = 0 := by
    have h := (hδ 0 A.zero_mem 0 A.zero_mem).1
    simp only [add_zero] at h
    linear_combination -h
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Ω), (∀ i ∈ s, f i ∈ A) →
      (∑ i ∈ s, f i) ∈ A ∧ ev (∑ i ∈ s, f i) = ∑ i ∈ s, ev (f i) ∧
        δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [A.zero_mem, hev0, hδ0]
    | insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self _ _)
      obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨A.add_mem hfi h1, by rw [(hev _ hfi _ h1).1, h2], by rw [(hδ _ hfi _ h1).1, h3]⟩
  have hevpow : ∀ n : ℕ, ev (x ^ n) = ev x ^ n := by
    intro n
    induction n with
    | zero => simpa using hev1
    | succ n ih => rw [pow_succ, (hev _ (A.pow_mem hx n) _ hx).2, ih, pow_succ]
  have hδpow : ∀ n : ℕ, δ (x ^ (n + 1)) = ((n : Ω) + 1) * ev x ^ n * δ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, (hδ _ (A.pow_mem hx _) _ hx).2, ih, hevpow]
      push_cast
      ring
  have hevnat : ∀ n : ℕ, ev (n : Ω) = n := by
    intro n
    induction n with
    | zero => simpa using hev0
    | succ n ih =>
      push_cast
      rw [(hev _ (A.natCast_mem n) _ A.one_mem).1, ih, hev1]
  set N := F.natDegree + 1 with hN
  have hD : (derivative F).eval x = ∑ i ∈ Finset.range N, F.coeff (i + 1) * ((i : Ω) + 1) * x ^ i := by
    rw [eval_eq_sum_range' (n := N)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_derivative]
    · exact lt_of_le_of_lt (natDegree_derivative_le F) (by omega)
  have hE : F.eval x = ∑ i ∈ Finset.range N, F.coeff (i + 1) * x ^ (i + 1) + F.coeff 0 * x ^ 0 := by
    rw [eval_eq_sum_range' (n := N + 1) (by omega), Finset.sum_range_succ']
  have hmemE : ∀ i ∈ Finset.range N, F.coeff (i + 1) * x ^ (i + 1) ∈ A :=
    fun i _ => A.mul_mem (hF _) (A.pow_mem hx _)
  have hmemD : ∀ i ∈ Finset.range N, F.coeff (i + 1) * ((i : Ω) + 1) * x ^ i ∈ A :=
    fun i _ => A.mul_mem (A.mul_mem (hF _) (A.add_mem (A.natCast_mem i) A.one_mem)) (A.pow_mem hx _)
  obtain ⟨hsA, -, hsδ⟩ := hsum _ _ hmemE
  obtain ⟨-, hsev, -⟩ := hsum _ _ hmemD
  rw [hE, (hδ _ hsA _ (A.mul_mem (hF 0) (A.pow_mem hx 0))).1, hsδ, hD, hsev, Finset.sum_mul]
  have hlast : δ (F.coeff 0 * x ^ 0) = 0 := by
    rw [pow_zero, mul_one]; exact hFδ 0
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hδ _ (hF _) _ (A.pow_mem hx _)).2, hδpow, hFδ, mul_zero, add_zero,
    (hev _ (A.mul_mem (hF _) (A.add_mem (A.natCast_mem i) A.one_mem)) _ (A.pow_mem hx _)).2,
    (hev _ (hF _) _ (A.add_mem (A.natCast_mem i) A.one_mem)).2,
    (hev _ (A.natCast_mem i) _ A.one_mem).1, hevnat, hev1, hevpow]
  ring

theorem evDerivation_eq_zero_on_henselizationIn_of_zero_on_subalgebra
    (K : IntermediateField k Ω) (hK : IsStandardSetup K) (hE2b : HenselizationInNormalForm K)
    (Sg : Subalgebra k Ω) (hnorm : ∀ s ∈ Sg, ‖s‖ ≤ 1) (hIC : IsIntegrallyClosed Sg)
    (hH : IsDominatedHenselianSubring (henselizationIn k (Sg : Set Ω)))
    (ev : Ω → Ω)
    (hev : ∀ a ∈ henselizationIn k (Sg : Set Ω), ∀ b ∈ henselizationIn k (Sg : Set Ω),
      ev (a + b) = ev a + ev b ∧ ev (a * b) = ev a * ev b)
    (hev1 : ev 1 = 1)
    (hevunit : ∀ a ∈ henselizationIn k (Sg : Set Ω), ‖a‖ = 1 → ev a ≠ 0)
    (δ : Ω → Ω)
    (hδ : ∀ a ∈ henselizationIn k (Sg : Set Ω), ∀ b ∈ henselizationIn k (Sg : Set Ω),
      δ (a + b) = δ a + δ b ∧ δ (a * b) = ev a * δ b + ev b * δ a)
    (hδS : ∀ s ∈ Sg, δ s = 0) :
    ∀ h ∈ henselizationIn k (Sg : Set Ω), δ h = 0 := by
  set A := henselizationIn k (Sg : Set Ω) with hAdef
  have hSgA : ∀ s ∈ Sg, s ∈ A := fun s hs => Curves.Local.Derivations.subset_henselizationIn' (k := k) (Sg : Set Ω) hs
  have hδ1 : δ 1 = 0 := hδS 1 Sg.one_mem
  have hδ0 : δ 0 = 0 := hδS 0 Sg.zero_mem
  have hcoefA : ∀ c : Ω, (∃ a ∈ Sg, ∃ s ∈ Sg, ‖s‖ = 1 ∧ c = a / s) → c ∈ A ∧ δ c = 0 := by
    rintro c ⟨a, ha, s, hs, hs1, rfl⟩
    have hsA := hSgA s hs
    have haA := hSgA a ha
    have hsinv : s⁻¹ ∈ A := hH.1.2 s hsA hs1
    have hcA : a / s ∈ A := by rw [div_eq_mul_inv]; exact A.mul_mem haA hsinv
    refine ⟨hcA, ?_⟩
    have hs0 : s ≠ 0 := by intro e; rw [e, norm_zero] at hs1; exact zero_ne_one hs1
    have e : s * (a / s) = a := by field_simp
    have h1 := (hδ s hsA (a / s) hcA).2
    rw [e, hδS a ha, hδS s hs, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (hevunit s hsA hs1)
  intro h hh
  obtain ⟨P, Q, G, η, hc, hGm, hG0, hG1, hGη, hη1, hQη, rfl⟩ := hE2b hK Sg hnorm hIC h hh
  have hPc : ∀ i, P.coeff i ∈ A ∧ δ (P.coeff i) = 0 := fun i => hcoefA _ (hc i).1
  have hQc : ∀ i, Q.coeff i ∈ A ∧ δ (Q.coeff i) = 0 := fun i => hcoefA _ (hc i).2.1
  have hGc : ∀ i, G.coeff i ∈ A ∧ δ (G.coeff i) = 0 := fun i => hcoefA _ (hc i).2.2
  have hGn : ∀ i, ‖G.coeff i‖ ≤ 1 := fun i => hH.1.1 _ (hGc i).1
  obtain ⟨η', hη'A, hroot', hsmall'⟩ := hH.2 G hGm (fun i => (hGc i).1) hG0 hG1
  have hηeq : η' = η := eq_of_isRoot_of_norm_lt_one G hGn hG1 hroot' hGη hsmall' hη1
  have hηA : η ∈ A := hηeq ▸ hη'A
  have hGd := evDerivation_eval_polynomial A ev δ hev hev1 hδ hδ1 G (fun i => (hGc i).1) (fun i => (hGc i).2) hηA
  rw [hGη.eq_zero, hδ0] at hGd
  have hG'A : (derivative G).eval η ∈ A := by
    refine eval_mem_of_coeff_mem (fun i => ?_) hηA
    rw [coeff_derivative]
    exact A.mul_mem (hGc _).1 (A.add_mem (A.natCast_mem i) A.one_mem)
  have hG'1 : ‖(derivative G).eval η‖ = 1 := norm_derivative_eval_eq_one G hGn hG1 hη1
  have hδη : δ η = 0 := (mul_eq_zero.1 hGd.symm).resolve_left (hevunit _ hG'A hG'1)
  have hPη := evDerivation_eval_polynomial A ev δ hev hev1 hδ hδ1 P (fun i => (hPc i).1) (fun i => (hPc i).2) hηA
  have hQη' := evDerivation_eval_polynomial A ev δ hev hev1 hδ hδ1 Q (fun i => (hQc i).1) (fun i => (hQc i).2) hηA
  rw [hδη, mul_zero] at hPη hQη'
  have hQA : Q.eval η ∈ A := eval_mem_of_coeff_mem (fun i => (hQc i).1) hηA
  have hQ0 : Q.eval η ≠ 0 := by intro e; rw [e, norm_zero] at hQη; exact zero_ne_one hQη
  have e : (P.eval η / Q.eval η) * Q.eval η = P.eval η := div_mul_cancel₀ _ hQ0
  have h2 := (hδ _ hh _ hQA).2
  rw [e, hPη, hQη', mul_zero, zero_add] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (hevunit _ hQA hQη)

end G2

end Foliation.CodimOne.CurvesInputs
