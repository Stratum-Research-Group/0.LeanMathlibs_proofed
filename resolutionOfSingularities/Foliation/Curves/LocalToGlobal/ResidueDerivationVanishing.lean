import Foliation.Curves.LocalToGlobal.StrictHenselianSetting
import Foliation.Curves.LocalToGlobal.CotangentQuotientConnection
import Foliation.Curves.LocalToGlobal.KummerGrading
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing Local.Derivations LocalToGlobal

section Ka

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [Algebra k Ω]

theorem derivation_Ka_eq_zero_of_eq_zero_on_base (K : IntermediateField k Ω) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))
    (h : ∀ a : algClosureInCompletion K, (a : Ω) ∈ K → D a = 0) : D = 0 := by
  have hle : K ≤ algClosureInCompletion K := fun x hx =>
    (IntermediateField.mem_restrictScalars _).2 ((algebraicClosure K Ω).algebraMap_mem ⟨x, hx⟩)
  letI : Algebra K (algClosureInCompletion K) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : CharZero K := charZero_of_injective_ringHom (f := algebraMap k K) (RingHom.injective _)
  have hcoe : ∀ (a : algClosureInCompletion K) (p : Polynomial K), ((Polynomial.aeval a p : algClosureInCompletion K) : Ω) = Polynomial.aeval (a : Ω) p := by
    intro a p
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    have := Polynomial.hom_eval₂ p (algebraMap K (algClosureInCompletion K)) (algClosureInCompletion K).val.toRingHom a
    have hc : (algClosureInCompletion K).val.toRingHom.comp (algebraMap K (algClosureInCompletion K)) = algebraMap K Ω := RingHom.ext fun _ => rfl
    rw [hc] at this; exact this
  refine Derivation.ext fun a => ?_
  have ha : IsAlgebraic K a := by
    have h1 : IsAlgebraic K (a : Ω) := by
      have h2 : (a : Ω) ∈ algebraicClosure K Ω := (IntermediateField.mem_restrictScalars _).1 a.2
      exact mem_algebraicClosure_iff.mp h2
    obtain ⟨p, hp0, hp⟩ := h1
    exact ⟨p, hp0, Subtype.val_injective (by rw [hcoe, hp]; rfl)⟩
  rw [Derivation.zero_apply]
  exact Algebra.derivation_eq_zero_of_isAlgebraic D (fun c => h _ c.2) ha

end Ka

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [Field E] [Algebra k E]

theorem residueDerivation_eq_zero_iff_ev_normalizedDerivation_eq_zero (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization]
    (hδ : ∀ x ∈ S.kummerNormalization, S.normalizedDerivation x ∈ S.kummerNormalization)
    (hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ x ∈ maximalIdeal S.kummerNormalization)
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0) :
    residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm = 0 ↔ ∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = 0 := by
  constructor
  · intro h0 h hh
    have := congrArg (fun D : Derivation ℤ (ResidueField S.kummerNormalization) (ResidueField S.kummerNormalization) =>
      D (residue S.kummerNormalization ⟨h, hh⟩)) h0
    simp only [residueDerivation_residue, Derivation.zero_apply, residue_eq_zero_iff] at this
    exact (hres _).mp this
  · intro hev
    ext a
    obtain ⟨x, rfl⟩ := residue_surjective a
    rw [residueDerivation_residue, Derivation.zero_apply, residue_eq_zero_iff, hres]
    exact hev x x.2

theorem ev_normalizedDerivation_eq_zero_iff_residueDerivation_eq_zero (S : StrictHenselianSetting k Ω E)
    (hlink : ∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = derivationToFun S.residueDerivation (S.residueEval h))
    (hKT : ∀ a ∈ S.residueField, ∃ h ∈ S.kummerNormalization, S.residueEval h = a) :
    (∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = 0) ↔ S.residueDerivation = 0 := by
  constructor
  · intro h0
    refine derivation_Ka_eq_zero_of_eq_zero_on_base S.residueField _ fun a ha => ?_
    obtain ⟨h, hh, hev⟩ := hKT _ ha
    have e1 := hlink h hh
    rw [h0 h hh, hev] at e1
    have e2 : derivationToFun S.residueDerivation (a : Ω) = ((S.residueDerivation a : algClosureInCompletion S.residueField) : Ω) := by
      simp only [derivationToFun, dif_pos a.2]
    apply Subtype.val_injective
    rw [← e2, ← e1]; rfl
  · intro h0 h hh
    rw [hlink h hh, h0]
    simp only [derivationToFun, Derivation.zero_apply, ZeroMemClass.coe_zero, dite_eq_ite, ite_self]

theorem residueDerivation_eq_zero_iff_residueDerivation_eq_zero (S : StrictHenselianSetting k Ω E) [IsLocalRing S.kummerNormalization]
    (hδ : ∀ x ∈ S.kummerNormalization, S.normalizedDerivation x ∈ S.kummerNormalization)
    (hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ x ∈ maximalIdeal S.kummerNormalization)
    (hres : ∀ x : S.kummerNormalization, x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0)
    (hlink : ∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = derivationToFun S.residueDerivation (S.residueEval h))
    (hKT : ∀ a ∈ S.residueField, ∃ h ∈ S.kummerNormalization, S.residueEval h = a) :
    residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hδ) hδm = 0 ↔ S.residueDerivation = 0 :=
  (residueDerivation_eq_zero_iff_ev_normalizedDerivation_eq_zero S hδ hδm hres).trans (ev_normalizedDerivation_eq_zero_iff_residueDerivation_eq_zero S hlink hKT)

theorem mem_maximalIdeal_Osharp_iff_ev_eq_zero_of_isStandard (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) [IsLocalRing S.kummerNormalization] (x : S.kummerNormalization) :
    x ∈ maximalIdeal S.kummerNormalization ↔ S.residueEval x = 0 := by
  obtain ⟨hH, hmem⟩ := hS.strictHenselization_henselian
  obtain ⟨hle, hloc, -⟩ := hS.strictHenselization_indEtale
  letI : Algebra S.kummerNormalization S.strictHenselization := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := hloc
  haveI : IsLocalRing S.strictHenselization := hH.toIsLocalRing
  have h1 : S.residueEval x = 0 ↔ ((algebraMap S.kummerNormalization S.strictHenselization x : S.strictHenselization) : E) ∈ S.residueEvalKernel := Iff.rfl
  rw [h1, ← hmem, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact ⟨fun hx hu => hx (isUnit_of_map_unit _ _ hu), fun hx hu => hx (hu.map _)⟩

theorem exists_ev_eq_of_mem_residueField_of_isStandard (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) (a : Ω) (ha : a ∈ S.residueField) :
    ∃ h ∈ S.kummerNormalization, S.residueEval h = a := by
  obtain ⟨h, hO, hres⟩ := hS.residueMap_surj a ha
  refine ⟨h, ?_, by rw [hS.residueEval_eq_residueMap h hO, hres]⟩
  have hK : h ∈ S.functionField := by
    have := hS.localRing_eq ▸ (show h ∈ (S.localRing : Set E) from hO)
    obtain ⟨x, y, -, rfl⟩ := this
    exact div_mem (hS.affineRing_le x.2) (hS.affineRing_le y.2)
  have : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    exact ⟨IntermediateField.algebraMap_mem _ (⟨h, hK⟩ : S.functionField), isIntegral_algebraMap (x := (⟨h, hO⟩ : S.localRing))⟩
  exact this

theorem residueDerivation_eq_zero_iff_ev_normalizedDerivation_eq_zero_of_isStandard (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) [IsLocalRing S.kummerNormalization]
    (hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hS.normalizedDerivation_mem x ∈ maximalIdeal S.kummerNormalization) :
    residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hS.normalizedDerivation_mem) hδm = 0 ↔
      ∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = 0 :=
  residueDerivation_eq_zero_iff_ev_normalizedDerivation_eq_zero S hS.normalizedDerivation_mem hδm (mem_maximalIdeal_Osharp_iff_ev_eq_zero_of_isStandard S hS)

theorem residueDerivation_eq_zero_iff_residueDerivation_eq_zero_of_isStandard (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) [IsLocalRing S.kummerNormalization]
    (hδm : ∀ x ∈ maximalIdeal S.kummerNormalization, restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hS.normalizedDerivation_mem x ∈ maximalIdeal S.kummerNormalization)
    (hlink : ∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = derivationToFun S.residueDerivation (S.residueEval h)) :
    residueDerivation (restrictDerivationToSubalgebra S.kummerNormalization S.normalizedDerivation hS.normalizedDerivation_mem) hδm = 0 ↔ S.residueDerivation = 0 :=
  residueDerivation_eq_zero_iff_residueDerivation_eq_zero S hS.normalizedDerivation_mem hδm (mem_maximalIdeal_Osharp_iff_ev_eq_zero_of_isStandard S hS) hlink (exists_ev_eq_of_mem_residueField_of_isStandard S hS)

end Foliation.Curves.LocalToGlobal
