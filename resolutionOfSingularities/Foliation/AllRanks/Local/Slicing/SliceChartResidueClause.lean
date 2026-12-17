import Foliation.AllRanks.Local.Slicing.ResiduesAlgebraic
import Foliation.AllRanks.Local.Slicing.SliceValuationGroupResidue
import Foliation.AllRanks.Local.Slicing.SliceChartKummerGaloisLift
import Foliation.AllRanks.Local.Slicing.SliceChartMonomials
import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.AllRanks.Local.Slicing.EnlargementGGTransfer

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Curves.Local.Derivations Polynomial

section Basis

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_of_basis_mem (κ J F0 : IntermediateField k E) (h1 : F0 ≤ κ) (hF0 : F0 ≤ J) {ι : Type*} [Fintype ι]
    (bs : Module.Basis ι F0 (IntermediateField.extendScalars h1))
    (hb : ∀ i, ((bs i : IntermediateField.extendScalars h1) : E) ∈ J) : κ ≤ J := by
  intro x hx
  let x' : IntermediateField.extendScalars h1 := ⟨x, (IntermediateField.mem_extendScalars _).2 hx⟩
  have hsum := bs.sum_repr x'
  have e : x = (IntermediateField.extendScalars h1).val x' := rfl
  rw [e, ← hsum, _root_.map_sum]
  refine J.sum_mem fun i _ => ?_
  rw [_root_.map_smul, Algebra.smul_def]
  exact J.mul_mem (hF0 (bs.repr x' i).2) (hb i)

end Basis

section Main

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 200000 in

theorem sliceChartResidueEnlargement_of_sliceFoliation (h6 : SliceProperties k Ω) : SliceChartResidueEnlargement k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hS cmp hcmp Vh hVh uth huth epsh heps qA ρH ups n' hHO MonH PosH e hMP hval
    hconv CH hrat hGGH h1
  classical
  have h5 := derivationAndFlowOnCompletion_holds k Ω
  have hP' : P.IsAdmissible n ρ := hP
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, -, -, hsub, hfix, -, hker, -⟩, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth
  have hk : ∀ c : k, epsh (completionFlow Vh uth (cmp (algebraMap k P.chart.R c))) = algebraMap k Ω c := by
    intro c
    have e0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) = 0 := P.normalizedDerivation.map_algebraMap c
    have h0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) ∈ P.chart.R := e0 ▸ P.chart.R.zero_mem
    have hV0 : Vh (cmp (algebraMap k P.chart.R c)) = 0 := by
      rw [hVh _ h0]
      have : (⟨P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E), h0⟩ : P.chart.R) = 0 := Subtype.ext e0
      rw [this, _root_.map_zero]
    rw [hfix _ hV0, heps.1]
    exact P.chart.toAmbient.commutes c
  let f := twistedEvalAlgHom P cmp Vh uth epsh hadd hmul hone hk
  have hfapp : ∀ z, f z = epsh (completionFlow Vh uth (cmp z)) := fun z => rfl
  have hf : ∀ z, jH z = 0 → f z = 0 := by
    intro z hz
    rw [twistedEvalAlgHom_apply, (hker z).mpr ((hS.2.1 z).mp hz), _root_.map_zero]
  let ρR := sliceEval P jH f hf
  have hρR : ∀ (z : P.chart.R) (w : EH) (hw : w ∈ jH.range), jH z = w → ρR ⟨w, hw⟩ = f z := by
    intro z w hw hz
    subst hz
    exact sliceEval_apply P jH f hf z hw
  have hepsH : ∀ (w : EH) (hw : w ∈ jH.range), P.slicePoint jH cmp Vh uth epsh w = ρR ⟨w, hw⟩ := by
    intro w hw
    have hex : ∃ z : P.chart.R, jH z = w := hw
    simp only [SliceChoices.slicePoint, dif_pos hex]
    rw [hρR _ w hw hex.choose_spec]
    rfl
  have hepsj : ∀ z : P.chart.R, P.slicePoint jH cmp Vh uth epsh (jH z) = f z := fun z =>
    (hepsH (jH z) (jH.mem_range_self z)).trans (hρR z _ _ rfl)
  have hch := hSH.isOfRationalType.1
  have hκR : ∀ c ∈ P.chart.κ, c ∈ P.chart.R := hch.isHenselizationAtOrigin.1
  have hfle : ∀ z, ‖f z‖ ≤ 1 := fun z => norm_epsh_le_one P hch cmp hcmp epsh heps _

  have hvD : D.IsValidWithoutDensity n ρ := hSH.satisfiesConditionsWithoutDensity
  have hOK : ∀ x ∈ D.localRing, x ∈ D.K := by
    intro x hx
    have : D.localRing ≤ D.K.toSubalgebra := Algebra.adjoin_le (by
      rintro _ ⟨a, b, -, rfl⟩; exact D.K.div_mem (hvD.A_subset_K a.2) (hvD.A_subset_K b.2))
    exact this hx
  have hHy : IsRationalChartData P.chart :=
    { isRational := hSH.isOfRationalType
      eq_div_of_mem_chartIntersectBase := hP1.2.2.2.2.2.2.2
      pow_mem_K := fun i => by rw [hvD.isWeakKummerData.2.2.1 i]; exact hOK _ (hvD.isWeakKummerData.2.1 i)
      m_pos := hvD.isWeakKummerData.1
      a_mem_K := fun a => hvD.A_subset_K a.2
      isAlgClosed := hvD.isAlgClosed }

  obtain ⟨hutR, hutcmp⟩ := huth
  have hut1 : ‖epsh uth‖ < 1 := by
    rw [← hutcmp, heps.1]
    apply (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp
    intro hu
    obtain ⟨-, -, ⟨w, hw, hwe⟩, -, -⟩ := hSl
    obtain ⟨-, hHL, hy, -, -⟩ := hch.isHenselizationAtOrigin
    haveI := hHL
    have hup : P.chart.u P.sliceCoordinate ∈ maximalIdeal P.chart.R := hy (.inr (.inr P.sliceCoordinate))
    apply (mem_maximalIdeal _).mp hup
    obtain ⟨hwR, hw0, hwi⟩ := hw
    have e : P.chart.u P.sliceCoordinate = (⟨w⁻¹, hwi⟩ : P.chart.R) * ⟨P.sliceElement, hutR⟩ := by
      apply Subtype.ext
      show ((P.chart.u P.sliceCoordinate : P.chart.R) : E) = w⁻¹ * P.sliceElement
      rw [show P.sliceElement = P.sliceCoefficient * laurentMonomial (scaledBoundary P.chart P.boundaryScale) P.sliceExponent from rfl, hwe, ← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
    rw [e]
    have hwu : IsUnit (⟨w⁻¹, hwi⟩ : P.chart.R) :=
      ⟨⟨⟨w⁻¹, hwi⟩, ⟨w, hwR⟩, Subtype.ext (inv_mul_cancel₀ hw0), Subtype.ext (mul_inv_cancel₀ hw0)⟩, rfl⟩
    exact hwu.mul hu
  have hclose : ∀ g : ChartCompletion P.chart, ‖epsh (completionFlow Vh uth g) - epsh g‖ < 1 := by
    intro g
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hsub g)
    rw [← _root_.map_sub, ← ha, _root_.map_mul, norm_mul]
    calc ‖epsh a‖ * ‖epsh uth‖ ≤ 1 * ‖epsh uth‖ :=
          mul_le_mul_of_nonneg_right (norm_epsh_le_one P hch cmp hcmp epsh heps a) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hut1
  have he'e : ∀ c (hc : c ∈ P.chart.κ), ‖P.chart.epsExtended c - f ⟨c, hκR c hc⟩‖ < 1 := by
    intro c hc
    rw [norm_sub_rev, epsExtended_of_mem P.chart (hκR c hc), hfapp, ← heps.1]
    exact hclose _

  have hV := sliceValuation_of_sliceFlow_of_sliceFoliation (derivationAndFlowOnCompletion_holds k Ω) h6 n ρ E D P EH jH cmp Vh uth epsh qA ρH
    ⟨hP', hGG, hS, hcmp, hVh, ⟨hutR, hutcmp⟩, heps⟩ ⟨hHO.1, hHO.2.1, hHO.2.2.1⟩
  dsimp only at hV
  obtain ⟨-, -, D4⟩ := hV

  have hrc : ∀ c (hc : c ∈ P.chart.κ), IsResidueAlgebraic CH hrat.1 (residueOrZero (f ⟨c, hκR c hc⟩)) := by
    intro c hc
    have hz := epsExtended_mem_relAlgClosure_of_mem_kappa hHy hc
    have hz1 : ‖P.chart.epsExtended c‖ ≤ 1 := by
      rw [epsExtended_of_mem P.chart (hκR c hc)]; exact hch.norm_toAmbient_le_one _
    obtain ⟨a, haK, hza⟩ := D4 _ hz hz1
    have ha1 : ‖a‖ ≤ 1 := by
      have e1 : a = P.chart.epsExtended c + (a - P.chart.epsExtended c) := by ring
      rw [e1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz1 (by rw [norm_sub_rev]; exact hza.le))
    have hfa : residueOrZero (f ⟨c, hκR c hc⟩) = residueOrZero a := by
      rw [residueOrZero_eq_iff (hfle _) ha1]
      have e1 : f ⟨c, hκR c hc⟩ - a = (f ⟨c, hκR c hc⟩ - P.chart.epsExtended c) + (P.chart.epsExtended c - a) := by ring
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hza)
      rw [norm_sub_rev]; exact he'e c hc
    rw [hfa]
    exact isResidueAlgebraic_residueOrZero_of_mem_algCl CH hrat.1 a haK ha1

  have hb := hval.toIsValidWithoutGoodOrDensity
  obtain ⟨hle, hfd⟩ := hch.κ_fin
  set F0 := IntermediateField.adjoin k (Set.range P.chart.transcendenceBasis)
  set M := IntermediateField.extendScalars hle
  haveI : FiniteDimensional F0 M := hfd
  haveI : Module.Free F0 M := Module.Free.of_divisionRing F0 M
  let bs := Module.finBasis F0 M
  let G : Finset E := Finset.univ.image P.chart.transcendenceBasis ∪ Finset.univ.image (fun i => ((bs i : M) : E))
  have hGκ : ∀ g ∈ G, g ∈ P.chart.κ := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact hch.transcendenceBasis_mem j
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact (IntermediateField.mem_extendScalars _).1 (bs i).2
  let val : E → unitBallResidueField Ω := fun g => residueOrZero (P.slicePoint jH cmp Vh uth epsh (P.sliceMapExtendByZero jH g))
  have hjE : ∀ g (hg : g ∈ P.chart.R), P.sliceMapExtendByZero jH g = jH ⟨g, hg⟩ := fun g hg => by
    unfold SliceChoices.sliceMapExtendByZero; exact dif_pos hg
  have hvalf : ∀ g (hg : g ∈ P.chart.κ), val g = residueOrZero (f ⟨g, hκR g hg⟩) := fun g hg => by
    simp only [val]; rw [hjE g (hκR g hg), hepsj]
  let S : Finset (unitBallResidueField Ω) := G.image val
  have hSr : ∀ β ∈ S, IsResidueAlgebraic CH hrat.1 β := by
    intro β hβ
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hβ
    rw [hvalf g (hGκ g hg)]; exact hrc g (hGκ g hg)
  obtain ⟨CH₂, hE, hrat₂, hhit⟩ := exists_enlarge_isResidueOfEps_finset hb.isAlgClosed hb.algClosedΩ hb.completeSpace CH hrat S hSr
  have hE' := hE
  obtain ⟨κ₂, R₂, hR, eps₂, rfl, -, -⟩ := hE'
  refine ⟨_, hE, hrat₂, enlarge_isFreeStronglyGood_of_isFreeStronglyGood hval CH hrat hE hrat₂ hGGH,
    sliceChartMonomialClause_of_isFiniteResidueEnlargement k Ω P jH qA _ n' ρH MonH PosH ∅ ups CH _ hE h1, ?_⟩

  set CH₂ := enlargeResidueField CH κ₂ R₂ hR eps₂ with hCH₂
  let fO : P.chart.R →+* Algebra.normLeOneValuationSubring Ω :=
    { toFun := fun z => ⟨f z, (Algebra.mem_normLeOneValuationSubring_iff _).2 (hfle z)⟩
      map_one' := Subtype.ext (_root_.map_one f)
      map_mul' := fun a b => Subtype.ext (_root_.map_mul f a b)
      map_zero' := Subtype.ext (_root_.map_zero f)
      map_add' := fun a b => Subtype.ext (_root_.map_add f a b) }
  let ψ : P.chart.κ →+* unitBallResidueField Ω := (residue (Algebra.normLeOneValuationSubring Ω)).comp (fO.comp (coeffFieldToSubringHom hκR))
  have hψ : ∀ x (hx : x ∈ P.chart.κ), ψ ⟨x, hx⟩ = residueOrZero (f ⟨x, hκR x hx⟩) := fun x hx => by
    rw [residueOrZero_of_norm_le_one _ (hfle _)]; rfl
  let φ₂ := residueEval CH₂ hrat₂.1
  let J : IntermediateField k E :=
    { carrier := {x | ∃ hx : x ∈ P.chart.κ, ψ ⟨x, hx⟩ ∈ φ₂.fieldRange}
      mul_mem' := fun {x y} hx hy => ⟨P.chart.κ.mul_mem hx.1 hy.1, by
        have e : (⟨x * y, P.chart.κ.mul_mem hx.1 hy.1⟩ : P.chart.κ) = ⟨x, hx.1⟩ * ⟨y, hy.1⟩ := rfl
        rw [e, _root_.map_mul]; exact mul_mem hx.2 hy.2⟩
      add_mem' := fun {x y} hx hy => ⟨P.chart.κ.add_mem hx.1 hy.1, by
        have e : (⟨x + y, P.chart.κ.add_mem hx.1 hy.1⟩ : P.chart.κ) = ⟨x, hx.1⟩ + ⟨y, hy.1⟩ := rfl
        rw [e, _root_.map_add]; exact add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c => ⟨P.chart.κ.algebraMap_mem c, by
        refine ⟨⟨algebraMap k EH c, CH₂.κ.algebraMap_mem c⟩, ?_⟩
        show residue _ (epsToUnitBall CH₂ hrat₂.1 (coeffFieldToSubringHom hrat₂.1.isHenselizationAtOrigin.1 _)) = residue _ (fO (coeffFieldToSubringHom hκR _))
        congr 1
        apply Subtype.ext
        show CH₂.toAmbient ⟨algebraMap k EH c, _⟩ = f ⟨algebraMap k E c, _⟩
        have e1 : (⟨algebraMap k EH c, hrat₂.1.isHenselizationAtOrigin.1 _ (CH₂.κ.algebraMap_mem c)⟩ : CH₂.R) = algebraMap k CH₂.R c :=
          rfl
        have e2 : (⟨algebraMap k E c, hκR _ (P.chart.κ.algebraMap_mem c)⟩ : P.chart.R) = algebraMap k P.chart.R c := rfl
        rw [e1, e2, AlgHom.commutes, AlgHom.commutes]⟩
      inv_mem' := fun x hx => ⟨P.chart.κ.inv_mem hx.1, by
        have e : (⟨x⁻¹, P.chart.κ.inv_mem hx.1⟩ : P.chart.κ) = (⟨x, hx.1⟩ : P.chart.κ)⁻¹ := rfl
        rw [e, map_inv₀]; exact inv_mem hx.2⟩ }
  have hGJ : ∀ g ∈ G, g ∈ J := by
    intro g hg
    refine ⟨hGκ g hg, ?_⟩
    obtain ⟨c'', hc''κ, hc''R, a, ha, hres⟩ := hhit (val g) (Finset.mem_image_of_mem val hg)
    refine ⟨⟨c'', hc''κ⟩, ?_⟩
    rw [hψ, ← hvalf g (hGκ g hg), ← hres]
    show residue _ (epsToUnitBall CH₂ hrat₂.1 (coeffFieldToSubringHom hrat₂.1.isHenselizationAtOrigin.1 _)) = _
    congr 1
    apply Subtype.ext
    exact ha.symm
  have hκJ : P.chart.κ ≤ J := le_of_basis_mem P.chart.κ J F0 hle
    (IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨j, rfl⟩
      exact hGJ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))))) bs
    (fun i => hGJ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

  let ιa : P.chart.κ →ₐ[k] P.chart.R := { toRingHom := coeffFieldToSubringHom hκR, commutes' := fun c => rfl }
  let ι : P.chart.κ →ₐ[k] EH := jH.comp ιa
  have hκH : P.sliceCoefficientField jH ≤ ι.fieldRange := by
    rw [SliceChoices.sliceCoefficientField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, (hjE x (hκR x hx)).symm⟩
  intro c hc
  obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 (hκH hc)
  obtain ⟨hxκ, hmem⟩ := hκJ x.2
  obtain ⟨c'', hc''⟩ := RingHom.mem_fieldRange.1 hmem
  refine ⟨c'', c''.2, hrat₂.1.isHenselizationAtOrigin.1 _ c''.2, ?_⟩
  have e1 : P.slicePoint jH cmp Vh uth epsh (ι x) = f ⟨x, hκR x hxκ⟩ := hepsj _
  rw [e1]
  have h2 : residueOrZero (CH₂.toAmbient ⟨c'', hrat₂.1.isHenselizationAtOrigin.1 _ c''.2⟩) = residueOrZero (f ⟨x, hκR x hxκ⟩) := by
    rw [← hψ x hxκ, ← hc'', residueOrZero_of_norm_le_one _ (hrat₂.1.norm_toAmbient_le_one _)]
    rfl
  exact (residueOrZero_eq_iff (hrat₂.1.norm_toAmbient_le_one _) (hfle _)).1 h2

end Main

end Foliation.AllRanks.Local.Slicing
