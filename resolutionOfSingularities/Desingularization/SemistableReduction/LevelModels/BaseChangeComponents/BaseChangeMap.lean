import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.FlatPushoutInjective

open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

section
variable {X₀ S S' T : Scheme.{u}} (f : X₀ ⟶ S) (c : T ⟶ S) (c' : S' ⟶ S) (jj : T ⟶ S') (hc : jj ≫ c' = c)

noncomputable def baseChangeMap : pullback f c ⟶ pullback f c' :=
  pullback.lift (pullback.fst f c) (pullback.snd f c ≫ jj) (by rw [Category.assoc, hc, pullback.condition])

@[simp] theorem baseChangeMap_fst : baseChangeMap f c c' jj hc ≫ pullback.fst f c' = pullback.fst f c := pullback.lift_fst _ _ _

@[simp] theorem baseChangeMap_snd : baseChangeMap f c c' jj hc ≫ pullback.snd f c' = pullback.snd f c ≫ jj := pullback.lift_snd _ _ _

theorem isPullback_baseChangeMap : IsPullback (baseChangeMap f c c' jj hc) (pullback.snd f c) (pullback.snd f c') jj := by
  refine IsPullback.of_right ?_ (baseChangeMap_snd f c c' jj hc) (IsPullback.of_hasPullback f c')
  rw [baseChangeMap_fst, hc]
  exact IsPullback.of_hasPullback f c

end

theorem iInf_ker_comp_eq_ker {h : ℕ} (G : Fin h → Scheme.{u}) {Y X' : Scheme.{u}} (γ : ∀ i, G i ⟶ Y) [IsIso (Sigma.desc γ)]
    (β : Y ⟶ X') [QuasiCompact β] : ⨅ i, (γ i ≫ β).ker = β.ker := by
  rw [← Scheme.Hom.ker_comp_of_isIso (Sigma.desc γ) β, ← Scheme.Hom.iInf_ker_openCover_map_comp (Sigma.desc γ ≫ β) (sigmaOpenCover G)]
  refine iInf_congr fun i => ?_
  show _ = (Sigma.ι G i ≫ Sigma.desc γ ≫ β).ker
  rw [Sigma.ι_desc_assoc]

end Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
