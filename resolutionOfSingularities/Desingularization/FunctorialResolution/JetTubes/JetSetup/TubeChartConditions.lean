import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.RegularityOverChartCovers
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

theorem regularOver_of_subsingleton {R : Type u} [CommRing R] [Subsingleton R] (J : Ideal R) (t : R) : RegularOverParameter J t := by
  intro j _ Qp _
  haveI : Subsingleton (Localization.Away j) := inferInstance
  haveI : Subsingleton (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j) :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim (a : Localization.Away j) b)⟩
  exact absurd (Subsingleton.elim (⊤ : Ideal (_root_.Desingularization.FunctorialResolution.FormalTubes.blowupChart J j)) Qp.asIdeal) (Qp.2.ne_top ∘ Eq.symm)

theorem tubeChartCondition_of_charts (T6 : S.TubeCover) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    (hch : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ) (hTk : ∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ^ k₀ ∈ J R)
    (hMap : S.TubeChartsMapSmoothly T6 Ach hco) (hPow : S.PowersRegularOver Ach hco J d) (hCoh : S.SupNormsCoherent Ach hco J) :
    S.TubeChartCondition T6 Ach J k₀ d := by
  haveI := S.perfectField
  unfold TubeChartCondition
  intro i j a' b' hi hj h₁ h₂ TA g Jm hg B₁ toB2 vZ
  have hM := hMap i j a' b' hi hj h₁ h₂ g Jm hg
  by_cases hnt : Nontrivial (Localization.Away (S.frameDeterminant B₁))
  · have hM' := hM hnt
    have hD := hM'.1
    have hIC := hM'.2.1
    have hT0 := hM'.2.2.1
    refine hM'.2.2.2.elim fun C hpt => ?_
    have hft : ∀ i, Algebra.FiniteType k (Ach i) := fun i => (Subalgebra.fg_iff_finiteType _).1 (hch i).1.1
    have hTk' : ∀ i, (⟨S.ambientCoordinate (Sum.inr (Sum.inl ())), hco i _⟩ : Ach i) ^ k₀ ∈ S.sectionIdeal Ach J i := by
      intro i
      refine Ideal.subset_span ?_
      refine ⟨(Ach i).pow_mem (hco i _) k₀, fun R hR => ?_⟩
      exact hTk R ((hch i).2 hR)
    have hCoh' : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
        (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) →
        0 < hahnNorm (y ⟨_, hco i (Sum.inr (Sum.inl ()))⟩) → hahnNorm (y ⟨_, hco i (Sum.inr (Sum.inl ()))⟩) < 1 →
        setNorm y (S.sectionIdeal Ach J i : Set (Ach i)) = setNorm y' (S.sectionIdeal Ach J i' : Set (Ach i')) := by
      intro κ _ _ hκ i i' y y' hv h0 h1
      unfold sectionIdeal
      rw [SmoothCovers.supNorm_span, SmoothCovers.supNorm_span]
      exact hCoh κ hκ i i' y y' hv h0 h1
    have m0 := SmoothCovers.regularOver_of_chartCover' hD hIC C
    have m1 := m0 hT0 hft (S.sectionIdeal Ach J) d k₀
    have m2 := m1 hTk'
    have m3 := m2 hPow
    refine (m3 hCoh').elim fun JB hJ => ?_
    refine ⟨JB, hJ.1, hJ.2.1, fun κ _ _ hκ ξ h0 h1 ξ₁ hσ hgm hl ha ht hx => ?_⟩
    refine (hJ.2.2 κ hκ ξ h0 h1).elim fun m' hm' => ?_
    refine hm'.elim fun hm hn => ?_
    refine ⟨_, _, ?_, hn.trans (congrArg (· ^ d) (SmoothCovers.supNorm_span _ _))⟩
    intro v _
    exact hpt κ hκ ξ h0 h1 ξ₁ hσ hgm hl ha ht hx m' hm v
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨⊤, trivial, regularOver_of_subsingleton _ _, fun κ _ _ _ ξ _ _ _ _ _ _ _ _ _ => ?_⟩
    exact absurd ((ξ.map_one.symm.trans (congrArg ξ (Subsingleton.elim (1 : Localization.Away (S.frameDeterminant B₁)) 0))).trans
      ξ.map_zero) one_ne_zero

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
