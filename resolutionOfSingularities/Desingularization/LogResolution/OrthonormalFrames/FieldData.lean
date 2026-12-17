import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalFrames.RadicialAlgHomExtension
import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
import Desingularization.CompleteValuedFields.AmalgamationDefs
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.VerticalExpansion

theorem fieldDataExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hGaussFieldExists : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hSig : FiberSystems.ExistsTowerFieldMap k p) (hTL : FiberSystems.TowerProperties.{u} p) (hMI : AlgClosedValuedFields.ExistsMaximalImmediate.{u})
    (hPB : AdditivePolynomials.OrthonormalPBasisStability.{u} p) (hAPB : AmalgamationOrthonormalBasis.{u} p) (hBoundedSeriesField : CompletedBoundedSeriesFieldExists.{u} p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hBE : FiberSystems.ExistsBigIsometricExtension k) : FieldDataExists k p := by
  intro K P _ _ _ _ _ v Gd ι n t s e' j hj S κ w β hv hFr hsj hBig hJ hCard hH3 hSt E₁
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hMaxi : FiberSystems.IsMaximalValuedField P := ⟨hBig.ac, hBig.sph, hBig.onto⟩
  obtain ⟨G⟩ := hGaussFieldExists j P hBig
  obtain ⟨Gn⟩ := hGaussFieldExists n P hBig
  have : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  obtain ⟨hint, -, ⟨d, bas, hbasI, hspan, horth⟩, ⟨e, c₀, hc₀, hrad⟩⟩ := hSt.quot
  obtain ⟨r, htow⟩ := hSt.tow
  let wO : Fin j → G.O := fun m => ⟨w m, (G.O_eq _).2 ⟨1, (hint m).1⟩⟩
  have hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    fun g hg => ((hTL j P hMaxi r w htow).2.1 g hg).1
  obtain ⟨-, σ, hσ, -⟩ := hSig j P G hBig r wO htow
  let basO : Fin d → G.O := fun i => ⟨bas i, (G.O_eq _).2 ⟨1, hbasI i⟩⟩
  have hb1 : ∀ i, ‖G.ψ (basO i)‖ ≤ 1 := fun i => by
    rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbasI i)
  obtain ⟨N, _, _, _, hNsph, hNimm⟩ := hMI G.E
  let f : G.E →+* N := algebraMap G.E N
  have hfi : ∀ x, ‖f x‖ = ‖x‖ := fun x => norm_algebraMap' N x
  obtain ⟨H, _, _, f', σ', hf'i, hσ'i, hcomm, hHsph, hopbH, hspanH, horthH⟩ :=
    hAPB G.E G.E N σ f d j (fun i => G.ψ (basO i)) (fun m => G.ψ (G.u m)) hσ.1 hfi hNsph hNimm hb1
      (fun x => inBasisSpan_of_spanning G wO σ hσ hsub basO hspan horth hb1 x)
      (fun c i => norm_coeff_le_norm_sum G wO σ hσ hsub basO horth hb1 c i) G.opb
  have : CharP H p := charP_of_injective_ringHom f'.injective p
  obtain ⟨H2, _, _, _, O2, ζ, z, hO2, hζ, hz, hdense, hopb2⟩ :=
    hBoundedSeriesField H (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Fin j) (fun i => f' (G.ψ (G.u i))) hopbH
  have hw0 : ∀ m, constantCoeff (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun m => (hint m).2
  let ξ0' := seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ
  let g₁ : P →+* H2 := ξ0'.comp (algebraMap P Gn.O)
  have hg₁ : ∀ x, ‖g₁ x‖ = ‖x‖ := fun x => by
    show ‖seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ (algebraMap P Gn.O x)‖ = _
    rw [norm_seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ hζ, coe_algebraMap_boundedSubalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  obtain ⟨S', _, _, _, _, f₁, f₂, hf₁, hf₂, hcompat⟩ :=
    hAm P H2 E₁.Q g₁ E₁.i.toRingHom (fun x => ⟨hg₁ x, E₁.iso x⟩)
  letI : Algebra k S' := (f₂.comp (algebraMap k E₁.Q)).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k S' c‖ = 1 := fun c hc => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hf₂, ← E₁.i.commutes, E₁.iso]
    exact hBig.triv c hc
  obtain ⟨Q, _, _, _, iQ, hQbig, hiQ, hcQ⟩ :=
    hBE S' htriv (max (Cardinal.mk H2 + Cardinal.mk K) Cardinal.aleph0)
  let f₂a : E₁.Q →ₐ[k] S' := { f₂ with commutes' := fun c => rfl }
  have hEi : ∀ x, ‖iQ (f₂ (E₁.i x))‖ = ‖x‖ := fun x => by rw [hiQ, hf₂, E₁.iso]
  let E : BigIsometricExtension k P := { Q := Q, big := hQbig, i := (iQ.comp f₂a).comp E₁.i, iso := hEi }
  refine ⟨E, iQ.comp f₂a, fun x => by show ‖iQ (f₂ x)‖ = _; rw [hiQ, hf₂], fun c => rfl, ?_⟩
  have : IsAlgClosed Q := hQbig.ac
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  let χ : H2 →+* Q := (iQ : S' →+* Q).comp f₁
  have hχ : ∀ x, ‖χ x‖ = ‖x‖ := fun x => by show ‖iQ (f₁ x)‖ = _; rw [hiQ, hf₁]
  have hξC : ∀ x : P, χ (ξ0' (algebraMap P Gn.O x)) = E.i x := fun x => by
    show iQ (f₁ (g₁ x)) = iQ (f₂ (E₁.i x))
    rw [← RingHom.comp_apply f₁ g₁, hcompat]; rfl
  let ΦO : S.M →+* Gn.O := RingHom.codRestrict S.Φ.toRingHom Gn.O
    (fun h => (Gn.O_eq _).2 ⟨_, fun I => S.vc.contr h I⟩)
  let φ : S.M →+* Q := χ.comp (ξ0'.comp ΦO)
  have hk : ∀ c : k, φ (algebraMap k S.M c) = algebraMap k Q c := fun c => by
    have h1 : ΦO (algebraMap k S.M c) = algebraMap P Gn.O (algebraMap k P c) := Subtype.ext (by
      show S.Φ (algebraMap k S.M c) = C (algebraMap k P c)
      rw [S.Φ.commutes, MvPowerSeries.algebraMap_apply])
    show χ (ξ0' (ΦO (algebraMap k S.M c))) = _
    rw [h1, hξC, E.i.commutes]
  obtain ⟨η, hη⟩ := exists_algHom_extension_of_radicial S.M S.a S.pow_mem φ hk
  let K'map : N →+* Q := χ.comp ((constCompletion O2 hO2 ζ).comp σ')
  have hK'i : ∀ y, ‖K'map y‖ = ‖y‖ := fun y => by
    show ‖χ (constCompletion O2 hO2 ζ (σ' y))‖ = _; rw [hχ, norm_constCompletion O2 hO2 ζ hζ, hσ'i]
  let κmap : H →+* Q := χ.comp (constCompletion O2 hO2 ζ)
  have hκi : ∀ y, ‖κmap y‖ = ‖y‖ := fun y => by
    show ‖χ (constCompletion O2 hO2 ζ y)‖ = _; rw [hχ, norm_constCompletion O2 hO2 ζ hζ]
  have hradG : ∀ i, ∃ g : G.O, ‖G.ψ (basO i) ^ p ^ e - σ (G.ψ g)‖ < 1 := by
    intro i
    obtain ⟨g, hgI, hg⟩ := hrad (bas i) (hbasI i)
    let g' : G.O := ⟨g, (G.O_eq _).2 ⟨1, hgI⟩⟩
    refine ⟨g', ?_⟩
    rw [apply_embedding_eq_embedding_substBounded G wO σ hσ hsub g', ← map_pow, ← map_sub, G.iso]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ hg) hc₀
    push_cast; rfl
  exact ⟨{
    η := η
    K' := K'map.fieldRange
    KK := χ.fieldRange ⊔ η.fieldRange.toSubfield
    le₁ := fun c => by
      rw [← hξC c]
      exact mem_fieldRange_of_eq_baseToAll_subst hj G Gn f' hf'i O2 hO2 ζ χ f σ' σ hcomm wO hσ hsub _ (algebraMap P G.O c)
        (by rw [coe_algebraMap_boundedSubalgebra, coe_algebraMap_boundedSubalgebra, subst_C, baseToAll_C])
    le₂ := by
      rintro x ⟨y, rfl⟩
      exact (le_sup_left : χ.fieldRange ≤ _) ⟨constCompletion O2 hO2 ζ (σ' y), rfl⟩
    sph := sphericallyComplete_fieldRange K'map hK'i hNsph
    small := cardLtResidueField_fieldRange_sup χ η hcQ
    u := fun i => K'map.rangeRestrictFieldEquiv (f (G.ψ (G.u i)))
    opb := isOrthonormalPBasis_map_ringEquiv K'map.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv K'map hK'i)
      (hPB.2.2.2 G.E N f (Fin j) (fun m => G.ψ (G.u m)) hfi G.opb hNsph hNimm)
    O := Gn.O
    O_eq := Gn.O_eq
    ξ := χ.comp ξ0'
    ξ_iso := fun F => by
      show ‖χ (ξ0' F)‖ = _; rw [hχ, norm_seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ hζ]
    ξ_C := hξC
    ξ_L := fun h F hF => by
      rw [hη h]
      show χ (ξ0' F) = χ (ξ0' (ΦO h))
      congr 2; exact Subtype.ext hF
    K'_O := fun F g hg hF => mem_fieldRange_of_eq_baseToAll_subst hj G Gn f' hf'i O2 hO2 ζ χ f σ' σ hcomm wO hσ hsub F
      ⟨g, (G.O_eq _).2 hg⟩ hF
    K'_imm := fun x hx hx0 => exists_baseToAll_norm_sub_div_lt hj G Gn f' hf'i O2 hO2 ζ χ f σ' σ hcomm wO hσ hsub hχ hζ hσ'i
      hfi hNimm x hx hx0
    u_eq := fun i F hF => by
      show K'map (f (G.ψ (G.u i))) = χ (ξ0' F)
      rw [seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf'i O2 hO2 ζ f σ' σ hcomm wO hσ hsub F (G.u i)
        (by rw [subst_coordinate G wO hw0 i]; exact hF)]
      rfl
    Kj := κmap.fieldRange
    KKj := χ.fieldRange
    Kj_eq := fieldRange_eq_sup_closure hj G Gn f' hf'i O2 hO2 ζ χ σ' basO hspanH
    Kj_sph := sphericallyComplete_fieldRange κmap hκi hHsph
    uj := fun i => κmap.rangeRestrictFieldEquiv (f' (G.ψ (G.u i)))
    uj_eq := fun i F hF => by
      show κmap (f' (G.ψ (G.u i))) = χ (ξ0' F)
      rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf'i O2 hO2 ζ F (G.u i) (by rw [hF, G.u_eq, baseToAll_X])]
      rfl
    opbj := isOrthonormalPBasis_map_ringEquiv κmap.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv κmap hκi) hopbH
    KKj_closed := isClosed_fieldRange χ hχ
    Kj_le := by rintro x ⟨y, rfl⟩; exact ⟨constCompletion O2 hO2 ζ y, rfl⟩
    O_le := fun F => ⟨ξ0' F, rfl⟩
    KK_eq := rfl
    εj := fun i => ⟨χ (ξ0' (Gn.u i)), ⟨_, rfl⟩⟩
    εj_eq := fun i F hF => by
      show χ (ξ0' (Gn.u i)) = χ (ξ0' F)
      rw [show Gn.u i = F from Subtype.ext ((Gn.u_eq i).trans hF.symm)]
    opbKj := isOrthonormalPBasis_coordinate_image hj G Gn f' hf'i O2 hO2 ζ χ hχ z hz hopb2
    ζ := boundedSeriesMap O2 hO2 ζ χ hχ hζ
    ζ_add := fun F F' F'' h => boundedSeriesMap_of_eq_add O2 hO2 ζ χ hχ hζ F F' F'' h
    ζ_mul := fun F F' F'' h => boundedSeriesMap_of_eq_mul O2 hO2 ζ χ hχ hζ F F' F'' h
    ζ_iso := norm_boundedSeriesMap O2 hO2 ζ χ hχ hζ
    ζ_C := boundedSeriesMap_of_eq_C O2 hO2 ζ χ hχ hζ
    ζ_O := fun g F h => boundedSeriesMap_of_coeff_eq hj G Gn f' hf'i O2 hO2 ζ χ hχ hζ g F h
    ζ_dense := exists_norm_sub_boundedSeriesMap_div_lt O2 hO2 ζ χ hχ hζ hdense
    rad := exists_orthonormal_radicial_basis_fieldRange G f' hf'i O2 hO2 ζ χ f σ' σ hcomm basO hχ hζ hσ'i e hradG hb1 hspanH horthH }⟩

end Desingularization.LogResolution.DeckTransformations
