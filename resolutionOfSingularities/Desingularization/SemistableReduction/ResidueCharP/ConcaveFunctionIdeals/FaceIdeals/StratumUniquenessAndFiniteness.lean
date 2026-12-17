import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.NonunitsSpan
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.StratumWhereMonomialIsUnit
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.GeneratedFaces
universe u

section
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem stratum_eq_of_componentsThrough_eq (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk)
    (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hMQ : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hSC : LogCharts.NoFreeCoordOfRadicalMonomials vk) (hKr : KrullDomainProperty vk) (hFP : FaceRadicalPrime vk)
    (hD : Desingularization.SemistableReduction.LevelIdeals.IsDiscretelyValued vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodModel X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      componentsThrough V (pullback X π₀) η = componentsThrough V (pullback X π₀) η' → η = η' := by
  intro K _ _ X π₀ V hGS R hR η hηV η' hη'V hRη hRη' hst hst' hcomps
  obtain ⟨hX, hπ₀, hVv, hOv, hgood⟩ := id hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdealSheaf V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hπ A hA hAV
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨s, hsA, hsU, a₀, hL⟩ := hGC K (pullback X π₀) A R hA hRA ⟨S, hSf, hSA, hS⟩ C
  obtain ⟨-, hspec⟩ := hB.away_chart hA hsA hsU.2.1
  have hRA' : R ∈ spec (away A s) := by rw [hspec]; exact ⟨hRA, hsU⟩
  have hA'V : spec (away A s) ⊆ V := by rw [hspec]; exact fun R' hR' => hAV hR'.1
  have hA'R : away A s ≤ R := (hB.spec_iff.mp hRA').2.1
  have hPtR : IsPoint R := ⟨A, hA, hRA⟩
  have hπR : pullback X π₀ R ⊆ R := (hI.at_pt hVo hπ hR).1
  have hQR : ∀ b ∈ C.monoid, monomialTerm C.e b ∈ R := monomialTerm_mem_of_isPoint hMQ hPtR hπR C
  have hchar : ∀ ζ ∈ V, R ≤ ζ → IsStratum (pullback X π₀) ζ → ∀ R' ∈ spec R,
      (∀ b ∈ C.monoid, b.1 ≠ 0 → ¬ IsUnitIn ζ (monomialTerm C.e b) → ¬ IsUnitIn R' (monomialTerm C.e b)) → R' ≤ ζ := by
    intro ζ hζV hRζ hstζ R' hR' hR'P
    let Fz : Set (k × (Fin C.r → ℤ)) := {b | b ∈ C.monoid ∧ b.1 ≠ 0 ∧ IsUnitIn ζ (monomialTerm C.e b)}
    have hF1 : ((1 : k), (0 : Fin C.r → ℤ)) ∈ Fz :=
      ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, one_ne_zero, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]; exact isUnitIn_one ζ⟩
    have hFmul : ∀ b ∈ Fz, ∀ b' ∈ Fz, (b.1 * b'.1, b.2 + b'.2) ∈ Fz := by
      rintro b1 ⟨h1, n1, u1⟩ b2 ⟨h2, n2, u2⟩
      exact ⟨Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid h1 h2, mul_ne_zero n1 n2, by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact isUnitIn_mul u1 u2⟩
    have hFz : ∀ b ∈ C.monoid, ∀ b' ∈ C.monoid, (b.1 * b'.1, b.2 + b'.2) ∈ Fz → b ∈ Fz := by
      rintro b hb b' hb' ⟨-, hn, hU⟩
      rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at hU
      exact ⟨hb, left_ne_zero_of_mul hn, isUnitIn_of_mul_left (hRζ (hQR b hb)) (hRζ (hQR b' hb')) hU⟩
    obtain ⟨ηF, hηFR, hFchar⟩ := hFP K (pullback X π₀) R hPtR C Fz (fun b hb => hb.1) hF1 hFmul hFz
    have hζR : ζ ∈ spec R := (hV.gen hVv hR).mpr ⟨hζV, hRζ⟩
    have hζηF : ζ ≤ ηF := (hFchar ζ hζR).mp (fun b hb hb1 hbF hU => hbF ⟨hb, hb1, hU⟩)
    have hR'ηF : R' ≤ ηF :=
      (hFchar R' hR').mp (fun b hb hb1 hbF hU => hR'P b hb hb1 (fun h => hbF ⟨hb, hb1, h⟩) hU)
    have hηFζ : ηF ≤ ζ := le_of_isStratum_of_not_isUnitIn_monomialTerm hB hV hCG hMF hVv hL hA'V hζV (le_trans hA'R hRζ) hstζ
      (hB.mid hηFR hRζ hζηF) (fun b hb hb1 h => (hFchar ηF hηFR).mpr le_rfl b hb hb1 (fun hF => h hF.2.2))
    exact le_trans hR'ηF hηFζ
  have key : ∀ ζ ∈ V, ∀ ζ' ∈ V, R ≤ ζ → R ≤ ζ' → IsStratum (pullback X π₀) ζ' →
      componentsThrough V (pullback X π₀) ζ = componentsThrough V (pullback X π₀) ζ' → ζ ≤ ζ' := by
    intro ζ hζV ζ' hζ'V hRζ hRζ' hstζ' hc
    apply hchar ζ' hζ'V hRζ' hstζ' ζ ((hV.gen hVv hR).mpr ⟨hζV, hRζ⟩)
    intro b hb hb1 hb' hbU
    have hbM : monomialTerm C.e b ∈ monomials (pullback X π₀) ζ' :=
      mem_monomials_pullback_of_le_of_isOver hB hV hI hX hπ₀ hVv hOv hR hζ'V hRζ' (hMQ K (pullback X π₀) R hPtR hπR C b hb hb1).1
    obtain ⟨ξ, hξc, hξU⟩ := exists_componentsThrough_not_isUnitIn hB hV hI hMQ hSC hKr hD hGS hζ'V hbM hb'
    rw [← hc] at hξc
    exact hξU (isUnitIn_mono hξc.2.1 hbU)
  exact le_antisymm (key η hηV η' hη'V hRη hRη' hst' hcomps) (key η' hη'V η hηV hRη' hRη hst hcomps.symm)

theorem exists_stratum_le_iff_ord_eq_zero (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk)
    (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hMQ : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hCF : LogCharts.FaceEqUnitFaceOfGeneralization vk) (hFP : FaceRadicalPrime vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodModel X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∃ η ∈ V, R ≤ η ∧ IsStratum (pullback X π₀) η ∧ IsUnitIn η m ∧
      ∀ ξ ∈ componentsThrough V (pullback X π₀) R, (η ≤ ξ ↔ ord (pullback X π₀) ξ m = 0) :=
  exists_stratum_isUnitIn_of_mem_monomials vk hB hV hI hGC hCG hMF hMQ hCF hFP

theorem eq_of_componentsThrough_eq (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk)
    (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hMQ : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hSC : LogCharts.NoFreeCoordOfRadicalMonomials vk) (hKr : KrullDomainProperty vk) (hFP : FaceRadicalPrime vk)
    (hD : Desingularization.SemistableReduction.LevelIdeals.IsDiscretelyValued vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodModel X π₀ V →
    ∀ R ∈ V, ∀ η ∈ V, ∀ η' ∈ V, R ≤ η → R ≤ η' → IsStratum (pullback X π₀) η → IsStratum (pullback X π₀) η' →
      componentsThrough V (pullback X π₀) η = componentsThrough V (pullback X π₀) η' → η = η' :=
  stratum_eq_of_componentsThrough_eq vk hB hV hI hGC hCG hMF hMQ hSC hKr hFP hD

theorem strata_finite_of_isDiscretelyValued (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hCG : LogCharts.PointsOfLogChartGood vk)
    (hMF : LogCharts.MonomialEqUnitMulTerm vk) (hD : Desingularization.SemistableReduction.LevelIdeals.IsDiscretelyValued vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodModel X π₀ V →
      (strata V (pullback X π₀)).Finite := by
  obtain ⟨ϖ, h0, hlt, hun⟩ := id hD
  exact strata_finite vk hB hV hI hGC hCG hMF Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated (fun K _ _ A hA => Desingularization.SemistableReduction.LevelIdeals.isNoetherianRing_of_isAffineChart hD hA) h0 hlt hun
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata
