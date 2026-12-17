import Foliation.AllRanks.Local.Slicing.NewChartGGDescent

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts CodimOne.Local GoodLocus Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def LiftedChartExtensionSpanFreeStronglyGood : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (C' : RationalChart D), C'.IsOfRationalType → ExtendsChart P.chart C' →
  ∀ (κ' : IntermediateField k E) (ι : C'.R →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → C'.R)
    (tE : Fin Q.sliceChart.d → C'.R), Q.IsLiftedChart newF ttF κ' C'.R ι yv tE → C'.κ = κ' →
    Set.range (chartVariables C') = Set.range (fun v => ((yv v : C'.R) : E)) →
    Set.range (chartBoundary C') = Set.range (fun b : Fin Q.sliceChart.r ⊕ Fin D.numBoundary =>
      ((yv (Sum.elim (fun i => .inl i) (fun i => .inr (.inl i)) b) : C'.R) : E)) →
    (∀ (z : E) (h : z ∈ C'.R) (h' : z ∈ C'.R), C'.toAmbient ⟨z, h⟩ = Q.extendedPoint (ι ⟨z, h'⟩)) →
  ∀ ext : Derivation k C'.R C'.R → Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), (∀ X a, ext X (ι a) = ι (X a)) →
    Module.Free (SliceCompletionWithVariable Q.sliceChart) (Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F C'.R C'.boundary : Set (Derivation k C'.R C'.R)))) ∧
    IsStronglyGood (Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F C'.R C'.boundary : Set (Derivation k C'.R C'.R))))

variable {k Ω}

def sumSumOptionEquivOptionSum (X Y Z : Type) : X ⊕ Y ⊕ Option Z ≃ Option (X ⊕ Y ⊕ Z) where
  toFun
    | .inl x => some (.inl x)
    | .inr (.inl y) => some (.inr (.inl y))
    | .inr (.inr none) => none
    | .inr (.inr (some z)) => some (.inr (.inr z))
  invFun
    | none => .inr (.inr none)
    | some (.inl x) => .inl x
    | some (.inr (.inl y)) => .inr (.inl y)
    | some (.inr (.inr z)) => .inr (.inr (some z))
  left_inv := by rintro (x | y | _ | z) <;> rfl
  right_inv := by rintro (_ | x | y | z) <;> rfl

set_option maxHeartbeats 1000000 in
theorem liftedChartIsFreeStronglyGood_of_extensionSpanGG (h11 : LiftedParametersExist k Ω) (hT : LiftedChartExtensionSpanFreeStronglyGood k Ω) : LiftedChartIsFreeStronglyGood k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨-, h11'⟩ := h11 n ρ E D P Q hQ
  obtain ⟨D1, -, h11''⟩ := h11' xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D2, hT'⟩ := hT n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨max D1 D2, fun N m hm hmN xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC C' hrat hext hR hκ hvars hbdy
    heps => ?_⟩
  obtain ⟨-, ⟨-, hgen, -⟩, -⟩ := h11'' N m (le_of_max_le_left hm) hmN xt xtt ttF yt atF newF hNP
  subst hR
  have hTT := hT' N m (le_of_max_le_right hm) hmN xt xtt ttF yt atF newF hNP C' hrat hext κ' ι yv tE hNC hκ hvars
    hbdy heps
  obtain ⟨-, -, -, hιy, -, -, -, halg, -, hH, hdense, -, -⟩ := hNC
  haveI hreg : IsRegularLocalRing C'.R := isRegularLocalRing_hensOrigin hH
  letI : Algebra κ' C'.R := (coeffFieldToRingHom hH.1).toAlgebra
  obtain ⟨hHL, hym, hspan, hUP⟩ := isHenselizationAtOrigin_of_isHenselizationAtOrigin hH
  haveI := charZero_coeffField (κ := κ')
  obtain ⟨φ0, -, -⟩ := hUP κ' (fun _ => (0 : κ')) (fun _ => Ideal.zero_mem _)

  have hco : Ideal.span (Set.range fun v => ι (yv v)) = varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    have e : {r : SliceCompletionWithVariable Q.sliceChart | ∃ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = newF v} = Set.range fun v => ι (yv v) := by
      ext r; constructor
      · rintro ⟨v, hv⟩
        refine ⟨v, IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ?_⟩
        rw [hv, hιy v]
      · rintro ⟨v, rfl⟩; exact ⟨v, hιy v⟩
    rw [← e]; exact hgen
  have hmX : varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ = maximalIdeal (SliceCompletionWithVariable Q.sliceChart) := Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X.symm
  let e : Q.LiftedChartVars ≃ Option (ChartVars Q.sliceChart) := sumSumOptionEquivOptionSum (Fin Q.sliceChart.r) (Fin D.numBoundary) (Fin Q.sliceChart.c)
  have h1 : ∀ z n, ι.toRingHom z ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ n ↔ z ∈ maximalIdeal C'.R ^ n := by
    intro z n
    constructor
    · exact mem_maximalIdeal_pow_of_map_mem_pow ι.toRingHom φ0 hym hspan e hco z n
    · intro hz
      have hle : maximalIdeal C'.R ≤ Ideal.comap ι.toRingHom (varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ) := by
        rw [← hspan, Ideal.span_le]; rintro _ ⟨v, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        show ι (yv v) ∈ _
        rw [← hco]; exact Ideal.subset_span ⟨v, rfl⟩
      exact (le_trans (Ideal.pow_right_mono hle n) (Ideal.le_comap_pow _ n)) hz
  have h1' : ∀ z n, ι z ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ n ↔ z ∈ maximalIdeal C'.R ^ n := h1
  have h2 : ∀ f n, ∃ z, f - ι z ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ n := fun f n => hdense f n
  set TT := logFoliationOn D.K D.F C'.R C'.boundary
  let ext := powerSeriesExtendDer ι h1' h2
  obtain ⟨hFree, hSG⟩ := hTT ext (fun X a => powerSeriesExtendDer_map h1' X a)
  letI : Algebra C'.R (SliceCompletionWithVariable Q.sliceChart) := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k C'.R (SliceCompletionWithVariable Q.sliceChart) := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  haveI : IsRegularLocalRing (SliceCompletionWithVariable Q.sliceChart) := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal Q.sliceChart.κ (Option (ChartVars Q.sliceChart))).1
  haveI : Module.Flat C'.R (SliceCompletionWithVariable Q.sliceChart) := powerSeries_flat_of_dense ι.toRingHom h1 h2
  haveI : IsLocalHom (algebraMap C'.R (SliceCompletionWithVariable Q.sliceChart)) := by
    refine ⟨fun z hz => ?_⟩
    by_contra hnu
    have hzm : z ∈ maximalIdeal C'.R := (mem_maximalIdeal _).2 hnu
    have := (h1 z 1).2 (by rw [pow_one]; exact hzm)
    rw [pow_one, hmX] at this
    exact (mem_maximalIdeal _).1 this hz
  have hm : (maximalIdeal C'.R).map (algebraMap C'.R (SliceCompletionWithVariable Q.sliceChart)) = maximalIdeal (SliceCompletionWithVariable Q.sliceChart) := by
    rw [← hspan, Ideal.map_span, ← hmX, ← hco, ← Set.range_comp]; rfl
  have hext' : IsDerivationExtension TT ext :=
    { map_add := fun X _ Y _ => powerSeriesExtendDer_add h1' X Y
      map_smul := fun a X _ => powerSeriesExtendDer_smul h1' a X
      apply_algebraMap := fun X _ f => powerSeriesExtendDer_map h1' X f
      map_lie := fun X _ Y _ => powerSeriesExtendDer_lie h1' X Y }
  have hH' : ExtensionMapsIntoMaximalIdeal TT ext := by
    intro X _ hX g
    rw [hm, ← hmX]
    exact powerSeriesExtendDer_mem_maximalIdeal h1' X hX g
  let W := Fin Q.sliceChart.d ⊕ Q.LiftedChartVars
  let w : Fin (Fintype.card W) → C'.R := fun i => Sum.elim tE yv ((Fintype.equivFin W).symm i)
  have hw : ∀ X ∈ TT, (∀ i, X (w i) = 0) → X = 0 := by
    intro X _ hX
    have hW : ∀ j : W, X (Sum.elim tE yv j) = 0 := fun j => by
      have := hX (Fintype.equivFin W j)
      simpa [w] using this
    apply derivation_eq_zero_of_kills_coeffField_and_vars hH X
    · exact derivation_kills_coeffField_of_kills_generators hH.1 tE halg X fun j => hW (.inl j)
    · exact fun v => hW (.inr v)
  obtain ⟨hfree, hfin, hsg⟩ := free_finite_isStronglyGood_of_baseChange_extendedDerivations hm TT ext hext' hH' w hw hFree hSG
  exact ⟨inferInstance, hfree, hfin, hsg⟩

end Foliation.AllRanks.Local.Slicing
