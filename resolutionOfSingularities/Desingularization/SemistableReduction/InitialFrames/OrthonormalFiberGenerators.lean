import Desingularization.SemistableReduction.InitialFrames.FiberRestriction
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

section
variable {k : Type u} [Field k] {L Q : Type u} [Field L] [Algebra k L] [NormedField Q]
  [IsUltrametricDist Q] [Algebra k Q] {n j : ℕ}

def HasOrthonormalFiberGenerators (Φ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (j : ℕ) : Prop :=
  ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q,
    (∀ l, y l ∈ Submodule.span Q (Set.range fun h : L => restrictToFrameVariables (j := j) (Φ h)) ∧ CoeffsNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

noncomputable def mapSubstRingHom (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q →+* MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q :=
  (substAlgHom (hasSubst_of_constantCoeff_zero hρ)).toRingHom.comp (map (g : Q →+* Q))

lemma mapSubstRingHom_apply (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) :
    mapSubstRingHom g ρ hρ f = subst ρ (map (g : Q →+* Q) f) := by
  rw [mapSubstRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

lemma mapSubstRingHom_smul (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (c : Q) (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) :
    mapSubstRingHom g ρ hρ (c • f) = g c • mapSubstRingHom g ρ hρ f := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, mapSubstRingHom_apply g ρ hρ (C c), map_C, subst_C]
  rfl

lemma mapSubstRingHom_C (g : Q ≃ₐ[k] Q) (ρ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (c : Q) :
    mapSubstRingHom g ρ hρ (C c) = C (g c) := by
  rw [mapSubstRingHom_apply, map_C, subst_C]
  rfl

theorem hasOrthonormalFiberGenerators_of_conj (Φ Φ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (g : Q ≃ₐ[k] Q) (hg : IsIsometric g)
    (ρ ρ₂ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) (hρ : ∀ l, CoeffsNormLeOne (ρ l) ∧ constantCoeff (ρ l) = 0)
    (hρ₂ : ∀ l, CoeffsNormLeOne (ρ₂ l) ∧ constantCoeff (ρ₂ l) = 0)
    (h1 : ∀ h, restrictToFrameVariables (j := j) (Φ' h) = subst ρ (map (g : Q →+* Q) (restrictToFrameVariables (j := j) (Φ h))))
    (hinv : ∀ f, subst ρ₂ (map (g.symm : Q →+* Q) (subst ρ (map (g : Q →+* Q) f))) = f) :
    HasOrthonormalFiberGenerators Φ j → HasOrthonormalFiberGenerators Φ' j := by
  rintro ⟨y, hy, hind⟩
  have hρ0 : ∀ l, constantCoeff (ρ l) = 0 := fun l => (hρ l).2
  set Lg := mapSubstRingHom g ρ hρ0 with hLg
  refine ⟨fun l => Lg (y l), fun l => ⟨?_, ?_⟩, fun G I => ?_⟩
  · have key : ∀ x ∈ Submodule.span Q (Set.range fun h : L => restrictToFrameVariables (j := j) (Φ h)),
        Lg x ∈ Submodule.span Q (Set.range fun h : L => restrictToFrameVariables (j := j) (Φ' h)) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        rw [hLg, mapSubstRingHom_apply, ← h1]
        exact Submodule.subset_span ⟨h, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x z _ _ hx hz => rw [map_add]; exact Submodule.add_mem _ hx hz
      | smul c x _ hx => rw [hLg, mapSubstRingHom_smul]; exact Submodule.smul_mem _ _ hx
    exact key _ (hy l).1
  · intro I
    show ‖coeff I (Lg (y l))‖ ≤ 1
    rw [hLg, mapSubstRingHom_apply]
    exact Desingularization.FiniteGeneration.SubstitutionOrder.norm_coeff_subst_le ρ (fun l => (hρ l).1) hρ0 (coeffsNormLeOne_map g hg (hy l).2) I
  · set G' := MvPolynomial.map (g.symm : Q →+* Q) G
    obtain ⟨I'', hI''⟩ := hind G' I
    have hLa : Lg (MvPolynomial.aeval y G') = MvPolynomial.aeval (fun l => Lg (y l)) G := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map,
        MvPolynomial.aeval_def]
      congr 1
      ext c : 1
      simp only [RingHom.comp_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [hLg, mapSubstRingHom_C]
      simp
    have hback : MvPolynomial.aeval y G' =
        subst ρ₂ (map (g.symm : Q →+* Q) (MvPolynomial.aeval (fun l => Lg (y l)) G)) := by
      rw [← hLa, hLg, mapSubstRingHom_apply, hinv]
    rw [hback] at hI''
    obtain ⟨I', hI'⟩ := Desingularization.FiniteGeneration.SubstitutionOrder.exists_norm_coeff_subst_le ρ₂ (fun l => (hρ₂ l).1) (fun l => (hρ₂ l).2)
      (map (g.symm : Q →+* Q) (MvPolynomial.aeval (fun l => Lg (y l)) G)) I''
    refine ⟨I', ?_⟩
    have e1 : ‖G'.coeff I‖ = ‖G.coeff I‖ := by
      rw [MvPolynomial.coeff_map]; exact isIsometric_symm g hg _
    have e2 : ‖coeff I' (map (g.symm : Q →+* Q) (MvPolynomial.aeval (fun l => Lg (y l)) G))‖ =
        ‖coeff I' (MvPolynomial.aeval (fun l => Lg (y l)) G)‖ := by
      rw [coeff_map]; exact isIsometric_symm g hg _
    rw [← e1, ← e2]
    exact hI''.trans hI'

lemma subst_map_symm_subst_map_of_comp_eq_X (g : Q ≃ₐ[k] Q) (ρ ρ₂ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q)
    (hρ : ∀ l, constantCoeff (ρ l) = 0) (hρ₂ : ∀ l, constantCoeff (ρ₂ l) = 0)
    (hc : (fun l => subst ρ₂ (map (g.symm : Q →+* Q) (ρ l))) = fun l => (X l : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q))
    (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Q) :
    subst ρ₂ (map (g.symm : Q →+* Q) (subst ρ (map (g : Q →+* Q) f))) = f := by
  rw [map_subst (hasSubst_of_constantCoeff_zero hρ), map_symm_map,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun l => constantCoeff_map_eq_zero g.symm (hρ l))
      (hasSubst_of_constantCoeff_zero hρ₂), hc, subst_self, id]

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberConjugation
