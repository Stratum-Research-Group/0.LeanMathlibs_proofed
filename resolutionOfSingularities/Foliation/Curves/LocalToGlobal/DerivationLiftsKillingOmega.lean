import Foliation.Curves.LocalToGlobal.StrictHenselDerivationBasis
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.CodimOne.CurvesInputs

open Curves.Local.Derivations Curves.Local.BoundedCase Curves.LocalToGlobal.CoordinateDerivation CurvesInputs Curves.LocalToGlobal.StrictHenselianSetting Curves.LocalToGlobal.DerivationFormula Curves.LocalToGlobal.DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E}

noncomputable def _root_.Foliation.Curves.LocalToGlobal.transportedDerivation (S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E) (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) (f : E) : E := S.residueEvalInv (derivationToFun V (S.residueEval f))

section Final
variable (hS : S.IsStandard) (hL1 : Curves.LocalToGlobal.CoefficientFieldLifts S)
include hS hL1

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_add (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) {f g : E} (hf : f ∈ S.liftFieldAlgClosure) (hg : g ∈ S.liftFieldAlgClosure) : Curves.LocalToGlobal.transportedDerivation S V (f + g) = Curves.LocalToGlobal.transportedDerivation S V f + Curves.LocalToGlobal.transportedDerivation S V g := by
  unfold Curves.LocalToGlobal.transportedDerivation
  have hfK := Curves.LocalToGlobal.DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf
  have hgK := Curves.LocalToGlobal.DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hg
  rw [hS.residueEval_add _ hf.1 _ hg.1, derivationToFun_add_of_mem _ hfK hgK, up_add hS hL1 (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka hfK) (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka hgK)]

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_mul (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) {f g : E} (hf : f ∈ S.liftFieldAlgClosure) (hg : g ∈ S.liftFieldAlgClosure) :
    Curves.LocalToGlobal.transportedDerivation S V (f * g) = f * Curves.LocalToGlobal.transportedDerivation S V g + g * Curves.LocalToGlobal.transportedDerivation S V f := by
  unfold Curves.LocalToGlobal.transportedDerivation
  have hfK := Curves.LocalToGlobal.DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf
  have hgK := Curves.LocalToGlobal.DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hg
  rw [hS.residueEval_mul _ hf.1 _ hg.1, derivationToFun_mul_of_mem _ hfK hgK,
    up_add hS hL1 ((algClosureInCompletion S.residueField).mul_mem hfK (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka hgK)) ((algClosureInCompletion S.residueField).mul_mem hgK (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka hfK)),
    up_mul hS hL1 hfK (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka hgK), up_mul hS hL1 hgK (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka hfK), up_ev hS hL1 hf, up_ev hS hL1 hg]

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_zero (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) : Curves.LocalToGlobal.transportedDerivation S V 0 = 0 := by
  unfold Curves.LocalToGlobal.transportedDerivation
  rw [residueEval_zero hS, derivationToFun_eq_apply _ (algClosureInCompletion S.residueField).zero_mem]
  have : (⟨0, (algClosureInCompletion S.residueField).zero_mem⟩ : algClosureInCompletion S.residueField) = 0 := rfl
  rw [this, map_zero, ZeroMemClass.coe_zero, Curves.LocalToGlobal.DerivationFormula.up_zero hS hL1]

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_algebraMap (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) (c : k) : Curves.LocalToGlobal.transportedDerivation S V (algebraMap k E c) = 0 := by
  unfold Curves.LocalToGlobal.transportedDerivation
  rw [hS.residueEval_algebraMap, derivationToFun_eq_apply _ ((algClosureInCompletion S.residueField).algebraMap_mem c)]
  have : (⟨algebraMap k Ω c, (algClosureInCompletion S.residueField).algebraMap_mem c⟩ : algClosureInCompletion S.residueField) = algebraMap k (algClosureInCompletion S.residueField) c := rfl
  rw [this, Derivation.map_algebraMap, ZeroMemClass.coe_zero, Curves.LocalToGlobal.DerivationFormula.up_zero hS hL1]

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_pow (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) {f : E} (hf : f ∈ S.liftFieldAlgClosure) (n : ℕ) :
    Curves.LocalToGlobal.transportedDerivation S V (f ^ n) = n * f ^ (n - 1) * Curves.LocalToGlobal.transportedDerivation S V f := by
  have hpow : ∀ m : ℕ, f ^ m ∈ S.liftFieldAlgClosure := by
    intro m; induction m with
    | zero => rw [pow_zero]; exact one_mem_coefficientField hS
    | succ m ih => rw [pow_succ]; exact Curves.LocalToGlobal.DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 ih hf
  induction n with
  | zero =>
    rw [pow_zero, show (1 : E) = algebraMap k E 1 from (map_one _).symm, Curves.LocalToGlobal.transportedDerivation_algebraMap hS hL1]; simp
  | succ n ih =>
    rw [pow_succ, Curves.LocalToGlobal.transportedDerivation_mul hS hL1 V (hpow n) hf, ih]
    rcases n with _ | n
    · simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      push_cast; ring

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_sum (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ i ∈ s, g i ∈ S.liftFieldAlgClosure) :
    Curves.LocalToGlobal.transportedDerivation S V (∑ i ∈ s, g i) = ∑ i ∈ s, Curves.LocalToGlobal.transportedDerivation S V (g i) := by
  classical
  have hsum : ∀ t ⊆ s, (∑ i ∈ t, g i) ∈ S.liftFieldAlgClosure := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simpa using zero_mem_coefficientField (S := S)
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact Curves.LocalToGlobal.DerivationFormula.add_mem_liftFieldAlgClosure hS hL1 (hg i (ht (Finset.mem_insert_self _ _))) (ih fun j hj => ht (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simpa using Curves.LocalToGlobal.transportedDerivation_zero hS hL1 V
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      Curves.LocalToGlobal.transportedDerivation_add hS hL1 V (hg i (Finset.mem_insert_self _ _)) (hsum s (Finset.subset_insert _ _)),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (fun t ht => hsum t (ht.trans (Finset.subset_insert _ _)))]

theorem _root_.Foliation.Curves.LocalToGlobal.inv_mem_liftFieldAlgClosure {f : E} (hf : f ∈ S.liftFieldAlgClosure) : f⁻¹ ∈ S.liftFieldAlgClosure := Curves.LocalToGlobal.DerivationFormula.inv_mem_liftFieldAlgClosure hS hL1 hf

theorem _root_.Foliation.Curves.LocalToGlobal.transportedDerivation_inv (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) {f : E} (hf : f ∈ S.liftFieldAlgClosure) : Curves.LocalToGlobal.transportedDerivation S V f⁻¹ = -(f⁻¹ ^ 2) * Curves.LocalToGlobal.transportedDerivation S V f := by
  by_cases h0 : f = 0
  · rw [h0, inv_zero, Curves.LocalToGlobal.transportedDerivation_zero hS hL1]; ring
  · have h1 := Curves.LocalToGlobal.transportedDerivation_mul hS hL1 V hf (Curves.LocalToGlobal.DerivationFormula.inv_mem_liftFieldAlgClosure hS hL1 hf)
    rw [mul_inv_cancel₀ h0, show (1 : E) = algebraMap k E 1 from (map_one _).symm, Curves.LocalToGlobal.transportedDerivation_algebraMap hS hL1] at h1
    have hinv : f⁻¹ * f = 1 := inv_mul_cancel₀ h0
    linear_combination (-f⁻¹) * h1 - Curves.LocalToGlobal.transportedDerivation S V f⁻¹ * hinv

theorem _root_.Foliation.Curves.LocalToGlobal.exists_derivation_lift_killing_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) :
    ∃ θ : Derivation k E E, S.ActsViaResidueEval θ V ∧ ∀ i, θ (S.scaledParam M i) = 0 := by
  have : CharZero k := hS.charZero
  obtain ⟨θ, hθ⟩ := Curves.LocalToGlobal.DerivationBasis.exists_derivation_transcendenceBasis_eq hS hL1
    (Sum.elim (fun i => S.scaledParam M i * S.residueEvalInv (derivationToFun (V) (S.frame.valuePow (M i))))
      (fun p' => S.residueEvalInv (derivationToFun V (S.residueCoord p'))))

  let Q : IntermediateField k E :=
    { carrier := {f | f ∈ S.liftFieldAlgClosure ∧ θ f = Curves.LocalToGlobal.transportedDerivation S V f}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨Curves.LocalToGlobal.DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 ha hb, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha', hb', Curves.LocalToGlobal.transportedDerivation_mul hS hL1 V ha hb]
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨Curves.LocalToGlobal.DerivationFormula.add_mem_liftFieldAlgClosure hS hL1 ha hb, by rw [map_add, ha', hb', Curves.LocalToGlobal.transportedDerivation_add hS hL1 V ha hb]⟩
      algebraMap_mem' := fun c => ⟨Curves.LocalToGlobal.DerivationFormula.algebraMap_mem_liftFieldAlgClosure hS hL1 c, by rw [Derivation.map_algebraMap, Curves.LocalToGlobal.transportedDerivation_algebraMap hS hL1]⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨Curves.LocalToGlobal.DerivationFormula.inv_mem_liftFieldAlgClosure hS hL1 ha, ?_⟩
        rw [Derivation.leibniz_inv, smul_eq_mul, ha', Curves.LocalToGlobal.transportedDerivation_inv hS hL1 V ha] }
  have hQ : ∀ f, f ∈ Q ↔ f ∈ S.liftFieldAlgClosure ∧ θ f = Curves.LocalToGlobal.transportedDerivation S V f := fun f => Iff.rfl
  have hFTQ : S.liftField ≤ Q := by
    show IntermediateField.adjoin k (Set.range S.residueCoordLift) ≤ Q
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p', rfl⟩
    refine (hQ _).2 ⟨Curves.LocalToGlobal.DerivationBasis.residueCoordLift_mem_liftFieldAlgClosure hS p', ?_⟩
    rw [show θ (S.residueCoordLift p') = _ from hθ (.inr p')]
    unfold Curves.LocalToGlobal.transportedDerivation
    rw [residueEval_residueCoordLift hS p']
    rfl
  have hmain : ∀ f ∈ S.liftFieldAlgClosure, θ f = Curves.LocalToGlobal.transportedDerivation S V f := by
    intro f hf
    have : CharZero Q := charZero_of_injective_algebraMap (algebraMap k Q).injective
    have hint : IsIntegral Q f := Curves.LocalToGlobal.DerivationBasis.isIntegral_of_le_intermediateField hFTQ hf.2.isIntegral
    set P := minpoly Q f with hP
    set q : Polynomial E := P.map (algebraMap Q E) with hq
    have hq0 : q.eval f = 0 := by rw [hq, Polynomial.eval_map_algebraMap, hP, minpoly.aeval]
    have hqd : q.derivative.eval f ≠ 0 := by
      rw [hq, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval Q f)
    have hcQ : ∀ i, q.coeff i ∈ Q := fun i => by rw [hq, Polynomial.coeff_map]; exact (P.coeff i).2
    have hcF : ∀ i, q.coeff i ∈ S.liftFieldAlgClosure := fun i => ((hQ _).1 (hcQ i)).1
    have hpow : ∀ m : ℕ, f ^ m ∈ S.liftFieldAlgClosure := by
      intro m; induction m with
      | zero => rw [pow_zero]; exact one_mem_coefficientField hS
      | succ m ih => rw [pow_succ]; exact Curves.LocalToGlobal.DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 ih hf

    have hθq := derivation_eval_polynomial θ q f
    rw [hq0, map_zero] at hθq
    have hDq : Curves.LocalToGlobal.transportedDerivation S V (q.eval f) =
        (∑ i ∈ Finset.range (q.natDegree + 1), Curves.LocalToGlobal.transportedDerivation S V (q.coeff i) * f ^ i) + q.derivative.eval f * Curves.LocalToGlobal.transportedDerivation S V f := by
      rw [Polynomial.eval_eq_sum_range, Curves.LocalToGlobal.transportedDerivation_sum hS hL1 V _ _ (fun i _ => Curves.LocalToGlobal.DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 (hcF i) (hpow i)),
        Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp), Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Curves.LocalToGlobal.transportedDerivation_mul hS hL1 V (hcF i) (hpow i), Curves.LocalToGlobal.transportedDerivation_pow hS hL1 V hf]
      ring
    rw [hq0, Curves.LocalToGlobal.transportedDerivation_zero hS hL1] at hDq
    have hcoef : ∀ i, θ (q.coeff i) = Curves.LocalToGlobal.transportedDerivation S V (q.coeff i) := fun i => ((hQ _).1 (hcQ i)).2
    simp only [hcoef] at hθq
    have : q.derivative.eval f * (θ f - Curves.LocalToGlobal.transportedDerivation S V f) = 0 := by linear_combination hDq - hθq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hqd)
  refine ⟨θ, fun f hf => ?_, fun i => ?_⟩
  · rw [hmain f hf]
    exact up_spec hS hL1 (Curves.LocalToGlobal.DerivationBasis.derivationToFun_mem_Ka (Curves.LocalToGlobal.DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf))
  · have hXF := (Curves.LocalToGlobal.liftedMonomial_spec hS hL1 (hM i)).1
    have hXne := X_ne_zero hS hL1 (hM i)
    have hX : θ (S.liftedMonomial (M i)) = S.residueEvalInv (derivationToFun (V) (S.frame.valuePow (M i))) := by
      rw [hmain _ hXF]; unfold Curves.LocalToGlobal.transportedDerivation; rw [(Curves.LocalToGlobal.liftedMonomial_spec hS hL1 (hM i)).2]
    have hn : θ (S.regularParams i) = S.scaledParam M i * S.residueEvalInv (derivationToFun (V) (S.frame.valuePow (M i))) := hθ (.inl i)
    unfold scaledParam at hn ⊢
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hX, hn, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

end Final

end Foliation.CodimOne.CurvesInputs
