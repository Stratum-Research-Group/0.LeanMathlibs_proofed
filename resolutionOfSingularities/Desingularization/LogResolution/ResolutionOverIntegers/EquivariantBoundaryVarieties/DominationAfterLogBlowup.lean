import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyMonomialNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace Domination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

lemma monogenic_and_isOpenSubspace_of_isLocallyMonomialNorm (hm : ModelProperties k) (hp : ValuativePointProperties k) (hi : IdealSheafProperties k) (hV : VarietyProperties k) (hic : IntegralClosureProperties k) (hprin : PrincipalOfNormPowEqMonomial k)
    (hl2 : BlowupOpenOfIdealNormEq k) {j} {F : EquivariantBoundaryVariety k K j} (τ : SncModelStructure F) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J)
    (hs : τ.IsLocallyMonomialNorm J) : (∀ R ∈ τ.V, IsPrincipalAt (pullback F.X J) R) ∧
    ∃ I, F.IsAdmissibleIdeal F.X I ∧ IsOpenSubspace τ.V (normalizedBlowup F.X I) ∧ IsOpenSubspace τ.V (normalizedBlowup F.X (idealMul I J)) := by
  have hXv : IsNormalVariety F.X := F.var
  obtain ⟨hWv, -, hMod, -⟩ := hm.var τ.model
  have hcosX : IsCosupportedIn F.X J F.π := fun R' hR' => by
    rw [← hi.pull_self hXv F.idl hR']; exact hJ.2.2 R' hR'
  have hpr : ∀ R ∈ τ.V, IsPrincipalAt (pullback F.X J) R := by
    intro R hR
    obtain ⟨B, hBc, hRB, hBV, m, -, hmono, n, hn, heq⟩ := hs R hR
    have hBW : spec B ⊆ τ.W := hBV.trans τ.op.1
    have hBo : IsOpenSubspace (spec B) τ.W := ⟨hBW, fun R' hR' => ⟨B, hBc, hR', subset_rfl⟩⟩
    have hBB : IsOpenSubspace (spec B) (spec B) := ⟨subset_rfl, fun R' hR' => ⟨B, hBc, hR', subset_rfl⟩⟩
    have hOv : LiesOver (spec B) F.X := fun R' hR' => hMod.1 R' (hBW hR')
    obtain ⟨hJidl, hJcos, -⟩ := hi.pull_idl hXv hBB hOv hJ.1
    have hnorm : ∀ w ∈ F.tube {R}, idealNorm (spec B) (pullback F.X J) w ^ n = w.v m := by
      rintro w ⟨h1, h2, R0, hR0, hc⟩
      rw [Set.mem_singleton_iff] at hR0
      subst hR0
      rw [hp.norm_res hWv hBW ⟨R0, hRB, hc⟩, hp.norm_pull hXv hWv hMod.1 hJ.1 ⟨R0, hBW hRB, hc⟩]
      exact heq w ⟨h1, h2, R0, hRB, hc⟩
    obtain ⟨hP1, hP2⟩ := hprin K j F τ.W (spec B) (pullback F.X J) R m n τ.model hBo hRB hJidl
      (hJcos _ hcosX) (hmono R hRB).1 (hmono R hRB).2.1 hn hnorm
    obtain ⟨-, -, T, hTfin, -, hT⟩ := hi.at_pt hBB hJidl hRB
    obtain ⟨g, hgT, hgu⟩ := hP1 T hTfin hT
    exact ⟨g, hP2 g (hT ▸ subset_spanIn T hgT) hgu⟩
  obtain ⟨I0, hI0, hWeq⟩ := τ.model
  have hop : IsOpenSubspace τ.V (normalizedBlowup F.X I0) := hWeq ▸ τ.op
  have hXm : F.IsBlowupModel F.X := (hm.self F).1
  have hQ : F.IsAdmissibleIdeal F.X (idealMul I0 J) := (hm.qops hXm (isOpenSubspace_self hV hXv) hI0 hJ).1
  refine ⟨hpr, I0, hI0, hop, hl2 K j F F.X τ.V (idealMul I0 J) I0 J hXm hQ hI0 hJ ?_ hop hpr (fun _ _ => rfl)⟩
  intro R _ x hx
  exact hic.span.2.2.1 (subset_spanIn _ hx)

end Domination

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Domination in
theorem dominatesAfterLogBlowup_of_properties {k : Type u} [CommRing k] (hm : ModelProperties k) (hp : ValuativePointProperties k) (hi : IdealSheafProperties k) (hV : VarietyProperties k)
    (hic : IntegralClosureProperties k) (hprin : PrincipalOfNormPowEqMonomial k) (hl2 : BlowupOpenOfIdealNormEq k) : DominatesAfterLogBlowup k := by
  intro K _ _ _ j F σ J hJ hsees
  rcases hsees with hs | ⟨σ1, hl, hs⟩
  · exact ⟨σ, Or.inl rfl, monogenic_and_isOpenSubspace_of_isLocallyMonomialNorm hm hp hi hV hic hprin hl2 σ hJ hs⟩
  · exact ⟨σ1, Or.inr hl, monogenic_and_isOpenSubspace_of_isLocallyMonomialNorm hm hp hi hV hic hprin hl2 σ1 hJ hs⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
