import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeFamily
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.KrullAndValuativeTopologyProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k]

section
open IntermediateField
variable {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem trdeg_sup_adjoin_eq_add_one_of_transcendental {l : IntermediateField k Ω} {T : Ω} (h : Transcendental l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1 := by
  set E := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hE
  have hle : l ≤ E := le_sup_left
  have hT : T ∈ E := (le_sup_right : k⟮T⟯ ≤ E) (mem_adjoin_simple_self k T)
  let _ : Algebra l E := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l E := (faithfulSMul_iff_algebraMap_injective l E).2 (algebraMap l E).injective
  let φ : E →ₐ[l] Ω := { E.val.toRingHom with commutes' := fun _ => rfl }
  have hφ : Function.Injective φ := Subtype.val_injective
  let T' : E := ⟨T, hT⟩
  have hsub : ∀ z ∈ E, z ∈ IntermediateField.adjoin l ({T} : Set Ω) := by
    intro z hz
    have : E ≤ (IntermediateField.adjoin l ({T} : Set Ω)).restrictScalars k := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (IntermediateField.adjoin l ({T} : Set Ω)).algebraMap_mem ⟨x, hx⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact mem_adjoin_simple_self l T
    exact this hz
  have hmap : (Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')).map φ =
      Algebra.adjoin l ({T} : Set Ω) := by
    rw [AlgHom.map_adjoin, Set.range_const, Set.image_singleton]; rfl
  have hbasis : IsTranscendenceBasis l (fun _ : PUnit.{u+1} => T') := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.2 fun ha => h (ha.algHom φ), ⟨fun e => ?_⟩⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hsub e e.2)
    rw [← hmap] at hr hs
    obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases hs0 : s' = 0
    · have : e = 0 := hφ (by rw [map_zero]; show (e : Ω) = 0; rw [hrs, hs0, map_zero, div_zero])
      rw [this]; exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s', hs'⟩ * Polynomial.X - Polynomial.C ⟨r', hr'⟩, fun hp => hs0 ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) hp
      have h1 := (by simpa [Polynomial.coeff_C] using this :
        (⟨s', hs'⟩ : Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')) = 0)
      exact congrArg Subtype.val h1
    · apply hφ
      have hs0' : φ s' ≠ 0 := fun h0 => hs0 (hφ (by rw [h0, map_zero]))
      have he : φ e = φ r' / φ s' := hrs
      simp only [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_zero]
      show φ s' * φ e - φ r' = 0
      rw [he, mul_div_cancel₀ _ hs0', sub_self]
  rw [← trdeg_add_eq k l (A := E), ← hbasis.cardinalMk_eq_trdeg]
  simp
end

theorem trdeg_eq_trdeg_add_one_of_adjoin_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K')
    (hind : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (hgen : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) :
    Algebra.trdeg k K' = Algebra.trdeg k K + 1 := by
  have htr : Transcendental i.fieldRange T := algebraicIndependent_unique_type_iff.1 hind
  have h1 := trdeg_sup_adjoin_eq_add_one_of_transcendental (k := k) htr
  have hsup : (i.fieldRange ⊔ IntermediateField.adjoin k {T} : IntermediateField k K') = ⊤ := by
    rw [← hgen, IntermediateField.adjoin_union, Set.range_const, ← AlgHom.coe_fieldRange,
      IntermediateField.adjoin_self]
  rw [hsup] at h1
  rw [← (IntermediateField.topEquiv (F := k) (E := K')).trdeg_eq, h1,
    (AlgEquiv.ofInjectiveField i).trdeg_eq]
  rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallPresentationExpansions
