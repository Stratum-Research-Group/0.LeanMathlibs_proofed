import Mathlib
import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution
import Foliation.Curves.GaloisCharts.GaloisChartDerivationRegularAtHeightOne

namespace Foliation.Curves.GaloisCharts
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

theorem chartDerivationPreservesIntegralClosure : ChartDerivationPreservesIntegralClosure.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ D _hD sX AX sW AW m hWS hm A G l hpc g ζ hch δ hδ
  obtain ⟨hAfg, hAfr, hAic, hAW, hAG, -, hAl⟩ := hpc
  obtain ⟨-, -, -, -, hdomM, hiso, -, -⟩ := hWS
  obtain ⟨-, -, -, hgm, hζ, hadj, -⟩ := hch
  have := perfectBaseField_of_charZero' k
  have hA : IsAffineChart A := by
    refine ⟨hAfg, hAfr, fun x hx => ?_⟩
    have := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hAfr
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
    exact y.2
  have hlocA : ∀ R ∈ spec A, IsLocalRingOfPiece k A R := by
    rintro R ⟨p, hp, rfl⟩; exact ⟨p, hp, (localizationSet_eq_localizationAt hp).symm⟩
  let t : Fin 1 → L := fun _ => ζ
  let T : Fin 1 → K := fun _ => 1
  have hrange : insert g (Set.range t) = ({g, ζ} : Set L) := by
    simp [t, Set.range_const]
  have hadj' : IntermediateField.adjoin K (insert g (Set.range t)) = ⊤ := by rw [hrange]; exact hadj
  have hmem : ∀ x, x ∈ integralClosureIn k A L ↔ IsIntegral A x := fun x => Iff.rfl
  have hA'ch : IsAffineChart (integralClosureIn k A L) :=
    isChart_integralClosure_of_finite A hA ({g, ζ} : Set L) (by simp) (fun z _ => Algebra.IsAlgebraic.isAlgebraic z) hadj
      (integralClosureIn k A L) (Set.ext hmem)
  obtain ⟨hA'n, hA'fr, hA'ic, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA'ch
  have hloc : ∀ x₀ : L, (∀ P : Ideal (integralClosureIn k A L), P.IsPrime → P.height = 1 →
      x₀ ∈ localizationAt (integralClosureIn k A L) P) → x₀ ∈ integralClosureIn k A L := by
    intro x₀ h
    obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.normalEqInfLocalizationsHeightOne.{u} (↥(integralClosureIn k A L)) L x₀ (fun p hp hp1 => by
      obtain ⟨a, b, hb, e⟩ := (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hp).1 (h p hp hp1)
      refine ⟨a, b, hb, ?_⟩
      show x₀ * (b : L) = a
      rw [e, div_mul_cancel₀ _ (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.coe_ne_zero_of_not_mem hb)])
    rw [ha]; exact a.2
  intro x hx
  refine hloc _ (fun P hP hP1 => ?_)
  have := hP
  exact derivation_regular_at_heightOnePrime D AW AX hdomM hiso A hA (fun R hR => hAW R (hlocA R hR)) l
    (fun R hR R₀ hR₀ hd => hAl R (hlocA R hR) R₀ hR₀ hd) m G hm (fun R hR => hAG R (hlocA R hR)) 1 T
    (fun _ => one_ne_zero) (fun E _ _ => by simp [T]) g t hgm (fun _ => by simp [t, T, hζ.pow_eq_one]) hadj'
    δ hδ (integralClosureIn k A L) hmem hA'ch P hP1 x hx

end Foliation.Curves.GaloisCharts
