import Foliation.AllRanks.Local.Slicing.SliceChartResidueClause
import Foliation.AllRanks.Local.Slicing.SliceChartSmallness
import Foliation.AllRanks.Local.Slicing.EnlargementWithRoots
import Foliation.AllRanks.Local.IndEtale.SliceChartMapFromLifting

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Curves.Local.Derivations

section Trans

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E}

theorem isFiniteResidueEnlargement_trans {C C₂ C₃ : RationalChart D} (h12 : IsFiniteResidueEnlargement C C₂) (h23 : IsFiniteResidueEnlargement C₂ C₃) :
    IsFiniteResidueEnlargement C C₃ := by
  classical
  obtain ⟨κ₂, R₂, hR₂, eps₂, rfl, ⟨hκ₂, hfd₂⟩, hext₂⟩ := h12
  obtain ⟨κ₃, R₃, hR₃, eps₃, rfl, ⟨hκ₃, hfd₃⟩, hext₃⟩ := h23
  change κ₂ ≤ κ₃ at hκ₃
  haveI : FiniteDimensional κ₂ (IntermediateField.extendScalars hκ₃) := hfd₃
  haveI : Module.Free κ₂ (IntermediateField.extendScalars hκ₃) := Module.Free.of_divisionRing _ _
  let bs := Module.finBasis κ₂ (IntermediateField.extendScalars hκ₃)
  let T : Finset E := Finset.univ.image (fun i => ((bs i : IntermediateField.extendScalars hκ₃) : E))
  have hT : ∀ t ∈ T, IsIntegral κ₂ t := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact (IsIntegral.of_finite κ₂ (bs i)).map (IsScalarTower.toAlgHom κ₂ (IntermediateField.extendScalars hκ₃) E)
  have hle : κ₃ ≤ coeffFieldAdjoin κ₂ T := le_of_basis_mem κ₃ (coeffFieldAdjoin κ₂ T) κ₂ hκ₃ le_coeffFieldAdjoin bs
    (fun i => mem_coeffFieldAdjoin_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨h2', hfd⟩ := exists_finiteDimensional_coeffFieldAdjoin_of_le (F := C.κ) (κ := κ₂) hT hκ₂ hfd₂
  have h13 : C.κ ≤ κ₃ := hκ₂.trans hκ₃
  have hsub : IntermediateField.extendScalars h13 ≤ IntermediateField.extendScalars h2' := hle
  have hfd13 : FiniteDimensional C.κ (IntermediateField.extendScalars h13) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hsub).toLinearMap
      (IntermediateField.inclusion hsub).toRingHom.injective
  refine ⟨κ₃, R₃, hR₂.trans hR₃, eps₃, rfl, ⟨h13, hfd13⟩, fun z => ?_⟩
  exact (hext₃ (Subalgebra.inclusion hR₂ z)).trans (hext₂ z)

end Trans

end Foliation.AllRanks.Local.Slicing

namespace Foliation.AllRanks.Local.Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 1000000 in

theorem sliceChartMonomialAndEmbedding_of_sliceFoliation (h6 : SliceProperties k Ω) : SliceChartMonomialAndEmbedding k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP
    hVal hConv CH hRat hGGH
  obtain ⟨CH₁, hE1, hrat1, hgg1, h1a, h1b, h1c⟩ := sliceChartMonomialClause_of_enlargeWithRoots k Ω (existsEnlargementWithRoots_holds k Ω) n ρ E D P hP hGG EH
    jH hSl cmp hcmp Vh hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal hConv CH hRat hGGH
  obtain ⟨CH₂, hE2, hrat2, hgg2, h1', hres⟩ := sliceChartResidueEnlargement_of_sliceFoliation k Ω h6 n ρ E D P hP hGG EH jH hSl cmp hcmp Vh
    hVh uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal hConv CH₁ hrat1 hgg1 ⟨h1a, h1b, h1c⟩
  obtain ⟨hfr, g, hi, hii, hiii, hex, hall⟩ := IndEtale.sliceChartMapCompatible_of_slice k Ω h6 n ρ E D P hP hGG EH jH hSl cmp hcmp Vh hVh
    uth huth epsh hepsh qA ρH ups n' hHO MonH PosH e hMP hVal hConv CH₂ hrat2 hgg2 h1' hres
  obtain ⟨h2a, h2b, h2c⟩ := h1'
  exact ⟨CH₂, isFiniteResidueEnlargement_trans hE1 hE2, hrat2, hgg2, h2a, h2b, h2c, hfr, g, hi, hii, hiii, hres, hex, hall⟩

theorem sliceChartLift_of_sliceFoliation (h6 : SliceProperties k Ω) : LowerRankChartMonomialForm k Ω :=
  sliceChartLift_of_parts k Ω (sliceChartMonomialAndEmbedding_of_sliceFoliation k Ω h6) (sliceChartSmallnessClause k Ω)

end Foliation.AllRanks.Local.Slicing
