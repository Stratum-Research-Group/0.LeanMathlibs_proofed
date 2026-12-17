import Foliation.AllRanks.Local.Slicing.SliceExtensionFreeAtCompletion
import Foliation.AllRanks.Local.Slicing.MeromorphicFieldUniqueness
import Foliation.AllRanks.Local.Slicing.HenselizationDerivations
import Foliation.AllRanks.Local.Slicing.ConjugatedDerivationDenominators
import Foliation.AllRanks.Local.IndEtale.FlatBaseChangeAndFreeness

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing TensorProduct

theorem mem_span_map_of_smul_mem_of_saturated_of_flat {A0 B : Type*} [CommRing A0] [IsDomain A0] [IsNoetherianRing A0] [CommRing B] [IsDomain B]
    [Algebra A0 B] [Module.Flat A0 B] (hinj : Function.Injective (algebraMap A0 B)) {N : ℕ}
    (L : Submodule A0 (Fin N → A0)) (hsat : ∀ a : A0, a ≠ 0 → ∀ x, a • x ∈ L → x ∈ L) (y : Fin N → B) (h : B)
    (h0 : h ≠ 0)
    (hy : h • y ∈ Submodule.span B ((fun x i => algebraMap A0 B (x i)) '' (L : Set (Fin N → A0)))) :
    y ∈ Submodule.span B ((fun x i => algebraMap A0 B (x i)) '' (L : Set (Fin N → A0))) := by
  classical
  set W := Submodule.span B ((fun x i => algebraMap A0 B (x i)) '' (L : Set (Fin N → A0))) with hW
  have htor : Submodule.torsion A0 ((Fin N → A0) ⧸ L) = ⊥ := by
    rw [eq_bot_iff]
    rintro q ⟨⟨a, ha⟩, hq⟩
    obtain ⟨x, rfl⟩ := L.mkQ_surjective q
    have : a • x ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]; exact hq
    exact (Submodule.Quotient.mk_eq_zero L).2 (hsat a (nonZeroDivisors.ne_zero ha) x this)
  have hB := Foliation.AllRanks.Local.IndEtale.torsionFreeFlatBaseChange A0 B hinj _ htor
  let π : (Fin N → B) →ₗ[B] B ⊗[A0] ((Fin N → A0) ⧸ L) :=
    Fintype.linearCombination B fun i => (1 : B) ⊗ₜ L.mkQ (Pi.single i 1)
  have hπ : ∀ x : Fin N → A0, π (fun i => algebraMap A0 B (x i)) = (1 : B) ⊗ₜ L.mkQ x := by
    intro x
    simp only [π, Fintype.linearCombination_apply, algebraMap_smul]
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum, tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, tmul_smul]
  have hWπ : W ≤ LinearMap.ker π := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hπ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).2 hx, tmul_zero])
  have hπy : π y = 0 := by
    have : π y ∈ Submodule.torsion B _ := ⟨⟨h, mem_nonZeroDivisors_of_ne_zero h0⟩, by
      show h • π y = 0
      rw [← map_smul]; exact hWπ hy⟩
    rwa [hB] at this
  let φ : (Fin N → A0) →ₗ[A0] (Fin N → B) := (Algebra.linearMap A0 B).compLeft (Fin N)
  let ψ : ((Fin N → A0) ⧸ L) →ₗ[A0] ((Fin N → B) ⧸ W) := L.liftQ ((W.mkQ.restrictScalars A0).comp φ) fun x hx =>
    (Submodule.Quotient.mk_eq_zero W).2 (Submodule.subset_span ⟨x, hx, rfl⟩)
  have key : (LinearMap.liftBaseChange B ψ).comp π = W.mkQ := by
    refine (Pi.basisFun B (Fin N)).ext fun i => ?_
    have e : (Pi.basisFun B (Fin N)) i = fun j => algebraMap A0 B ((Pi.single i 1 : Fin N → A0) j) := by
      funext j
      rw [Pi.basisFun_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [LinearMap.comp_apply, e, hπ, LinearMap.liftBaseChange_tmul, _root_.one_smul]
    rfl
  have := LinearMap.congr_fun key y
  rw [LinearMap.comp_apply, hπy, map_zero] at this
  exact (Submodule.Quotient.mk_eq_zero W).1 this.symm

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

section Co

variable {DH : UniformizationData k Ω E} (C : RationalChart DH) (hC : C.IsChart)

def chartGeneratorPoints : Fin C.d ⊕ ChartVars C → C.R := Sum.elim (fun j => ⟨C.transcendenceBasis j, hC.isHenselizationAtOrigin.1 _ (hC.transcendenceBasis_mem j)⟩) C.vars

def chartGeneratorWeights : Fin C.d ⊕ ChartVars C → C.R := Sum.elim (fun _ => 1) (Sum.elim C.monomialParam (Sum.elim C.boundaryParam fun _ => 1))

theorem isAlgebraic_of_mem_coeffField_of_isChart (hC : C.IsChart) {c : E} (hc : c ∈ C.κ) : IsAlgebraic (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) c := by
  obtain ⟨h, hf⟩ := hC.κ_fin
  exact (isAlgebraic_algHom_iff (IntermediateField.extendScalars h).val Subtype.val_injective).2
    (Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : IntermediateField.extendScalars h))

end Co

variable (Q : SliceLiftChoices P) {n ρ : ℕ}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_span_sliceExtensions_of_smul_mem (hQ : Q.IsAdmissible n ρ) (T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart))
    (hlog : ∀ b, T (sliceToCompletionHom Q (Q.sliceChart.boundary b)) ∈ Ideal.span {sliceToCompletionHom Q (Q.sliceChart.boundary b)}) (hnone : T (X none) = 0)
    (h : SliceCompletionWithVariable Q.sliceChart) (h0 : h ≠ 0)
    (hT : h • T ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) |
      ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0}) :
    T ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) |
      ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0} := by
  classical
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hC := hRat.1
  have hH := hC.isHenselizationAtOrigin
  have hk := hH.1
  obtain ⟨-, -, -, -, -, -, -, hc, hincl, -, -, -⟩ := postHolds_components Q hQ
  set φ := sliceToCompletionHom Q with hφ
  have hinj : Function.Injective φ := Function.Injective.of_comp (f := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) (chartToCompletionFraction_injective Q hQ)
  have hφv : ∀ v, φ (Q.sliceChart.vars v) = X (some v) := fun v => by rw [hφ, sliceToCompletionHom, RingHom.comp_apply, hc.2 v, hincl.1]
  have hφc : ∀ c : Q.sliceChart.κ, φ ⟨c, hk c c.2⟩ = MvPowerSeries.C c := fun c => by
    rw [hφ, sliceToCompletionHom, RingHom.comp_apply, hc.1 c (hk c c.2), hincl.2.1]
  have hX0 : ∀ v, (X (some v) : SliceCompletionWithVariable Q.sliceChart) ≠ 0 := fun v h => by
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (some v) 1)) h
    rw [MvPowerSeries.coeff_index_single_self_X, map_zero] at this
    exact one_ne_zero this
  have hw0 : ∀ i, φ (chartGeneratorWeights Q.sliceChart i) ≠ 0 := by
    rintro (j | i | i | p)
    · simp [chartGeneratorWeights]
    · exact fun h => hX0 _ ((hφv (.inl i)).symm.trans h)
    · exact fun h => hX0 _ ((hφv (.inr (.inl i))).symm.trans h)
    · simp [chartGeneratorWeights]
  letI : Algebra Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) := φ.toAlgebra
  haveI : Module.Flat Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) := flat_sliceToCompletionHom hk hH hc hincl
  haveI := isRegularLocalRing_hensOrigin hH
  let e := Fintype.equivFin (Fin Q.sliceChart.d ⊕ ChartVars Q.sliceChart)
  let L : Submodule Q.sliceChart.R (Fin (Fintype.card (Fin Q.sliceChart.d ⊕ ChartVars Q.sliceChart)) → Q.sliceChart.R) :=
    { carrier := {x | ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∀ i, th (chartGeneratorPoints Q.sliceChart hC i) = x (e i) * chartGeneratorWeights Q.sliceChart i}
      add_mem' := by
        rintro x y ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
        exact ⟨a + b, add_mem ha hb, fun i => by rw [Derivation.add_apply, h1, h2, Pi.add_apply, _root_.add_mul]⟩
      zero_mem' := ⟨0, zero_mem _, fun i => by simp⟩
      smul_mem' := by
        rintro c x ⟨a, ha, h1⟩
        exact ⟨c • a, Submodule.smul_mem _ _ ha, fun i => by
          rw [Derivation.smul_apply, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, _root_.mul_assoc]⟩ }
  have hsat : ∀ a : Q.sliceChart.R, a ≠ 0 → ∀ x, a • x ∈ L → x ∈ L := by
    rintro a ha x ⟨th, hth, h1⟩
    obtain ⟨-, θ, hθ, hres⟩ := Submodule.mem_inf.1 hth
    have ha0 : (a : Q.sliceAmbient) ≠ 0 := fun h => ha (Subtype.ext h)
    have hval : ∀ i, ((a : Q.sliceAmbient)⁻¹ • θ) (chartGeneratorPoints Q.sliceChart hC i) = ((x (e i) * chartGeneratorWeights Q.sliceChart i : Q.sliceChart.R) : Q.sliceAmbient) := fun i => by
      rw [Derivation.smul_apply, hres, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      push_cast
      rw [_root_.mul_assoc, ← _root_.mul_assoc, inv_mul_cancel₀ ha0, _root_.one_mul]
    have hR : ∀ z ∈ Q.sliceChart.R, ((a : Q.sliceAmbient)⁻¹ • θ) z ∈ Q.sliceChart.R := by
      refine derivation_mem_of_isHenselizationAtOrigin _ _ _ hH _ (fun c hc' => ?_) fun v => hval (.inr v) ▸ SetLike.coe_mem _
      refine derivation_mem_of_isAlgebraic_subfield _ Q.sliceChart.κ Q.sliceChart.R hk (IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis)) ?_ c hc'
        (isAlgebraic_of_mem_coeffField_of_isChart Q.sliceChart hC hc')
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact ⟨hC.transcendenceBasis_mem j, hval (.inl j) ▸ SetLike.coe_mem _⟩
    let th' : Derivation k Q.sliceChart.R Q.sliceChart.R := Derivation.mk'
      { toFun := fun z => ⟨_, hR z z.2⟩
        map_add' := fun x y => Subtype.ext (map_add ((a : Q.sliceAmbient)⁻¹ • θ) _ _)
        map_smul' := fun c x => Subtype.ext (((a : Q.sliceAmbient)⁻¹ • θ).map_smul c _) }
      fun x y => Subtype.ext (((a : Q.sliceAmbient)⁻¹ • θ).leibniz _ _)
    have hth' : ∀ i, th' (chartGeneratorPoints Q.sliceChart hC i) = x (e i) * chartGeneratorWeights Q.sliceChart i := fun i => Subtype.ext (hval i)
    refine ⟨th', Submodule.mem_inf.2 ⟨?_, _, Submodule.smul_mem _ _ hθ, fun _ => rfl⟩, hth'⟩
    rintro (i | i)
    · exact Ideal.mem_span_singleton'.2 ⟨_, (hth' (.inr (.inl i))).symm⟩
    · exact Ideal.mem_span_singleton'.2 ⟨_, (hth' (.inr (.inr (.inl i)))).symm⟩

  have hcoT : ∃ y : Fin (Fintype.card (Fin Q.sliceChart.d ⊕ ChartVars Q.sliceChart)) → SliceCompletionWithVariable Q.sliceChart,
      ∀ i, T (φ (chartGeneratorPoints Q.sliceChart hC i)) = y (e i) * φ (chartGeneratorWeights Q.sliceChart i) := by
    have : ∀ i, ∃ w, T (φ (chartGeneratorPoints Q.sliceChart hC i)) = w * φ (chartGeneratorWeights Q.sliceChart i) := by
      rintro (j | i | i | p)
      · exact ⟨_, (_root_.mul_one _).symm.trans (congrArg _ (_root_.map_one φ).symm)⟩
      · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog (.inl i)); exact ⟨w, hw.symm⟩
      · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hlog (.inr i)); exact ⟨w, hw.symm⟩
      · exact ⟨_, (_root_.mul_one _).symm.trans (congrArg _ (_root_.map_one φ).symm)⟩
    choose w hw using this
    exact ⟨fun j => w (e.symm j), fun i => by simp only [Equiv.symm_apply_apply]; exact hw i⟩
  obtain ⟨y, hy⟩ := hcoT
  have hup : ∀ T' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) |
      ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, (∀ z, T (φ z) = φ (th z)) ∧ T (X none) = 0},
      ∃ y' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) ((fun x i => algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) (x i)) '' (L : Set (Fin (Fintype.card (Fin Q.sliceChart.d ⊕ ChartVars Q.sliceChart)) → Q.sliceChart.R))),
        ∀ i, T' (φ (chartGeneratorPoints Q.sliceChart hC i)) = y' (e i) * φ (chartGeneratorWeights Q.sliceChart i) := by
    intro T' hT'
    induction hT' using Submodule.span_induction with
    | mem T' hm =>
      obtain ⟨th, hth, h1, -⟩ := hm
      have : ∀ i, ∃ w, th (chartGeneratorPoints Q.sliceChart hC i) = w * chartGeneratorWeights Q.sliceChart i := by
        rintro (j | i | i | p)
        · exact ⟨_, (_root_.mul_one _).symm⟩
        · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((Submodule.mem_inf.1 hth).1 (.inl i)); exact ⟨w, hw.symm⟩
        · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((Submodule.mem_inf.1 hth).1 (.inr i)); exact ⟨w, hw.symm⟩
        · exact ⟨_, (_root_.mul_one _).symm⟩
      choose w hw using this
      exact ⟨_, Submodule.subset_span ⟨fun j => w (e.symm j), ⟨th, hth, fun i => by
        simp only [Equiv.symm_apply_apply]; exact hw i⟩, rfl⟩, fun i => by
          simp only [Equiv.symm_apply_apply]
          rw [h1, hw, _root_.map_mul]; rfl⟩
    | zero => exact ⟨0, zero_mem _, fun i => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨y1, m1, e1⟩ := ha
      obtain ⟨y2, m2, e2⟩ := hb
      exact ⟨y1 + y2, add_mem m1 m2, fun i => by rw [Derivation.add_apply, e1, e2, Pi.add_apply, _root_.add_mul]⟩
    | smul r a _ ha =>
      obtain ⟨y1, m1, e1⟩ := ha
      exact ⟨r • y1, Submodule.smul_mem _ _ m1, fun i => by
        rw [Derivation.smul_apply, e1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, _root_.mul_assoc]⟩
  obtain ⟨y', hy'm, hy'⟩ := hup _ hT
  have hyy : h • y = y' := funext fun j => by
    obtain ⟨i, rfl⟩ := e.surjective j
    have := hy' i
    rw [Derivation.smul_apply, hy, smul_eq_mul, ← _root_.mul_assoc] at this
    exact mul_right_cancel₀ (hw0 i) this
  have hmem := mem_span_map_of_smul_mem_of_saturated_of_flat hinj L hsat y h h0 (hyy ▸ hy'm)
  have hdown : ∀ y'' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) ((fun x i => algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) (x i)) '' (L : Set (Fin (Fintype.card (Fin Q.sliceChart.d ⊕ ChartVars Q.sliceChart)) → Q.sliceChart.R))),
      ∃ T' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) |
        ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, (∀ z, T (φ z) = φ (th z)) ∧ T (X none) = 0},
        T' (X none) = 0 ∧ ∀ i, T' (φ (chartGeneratorPoints Q.sliceChart hC i)) = y'' (e i) * φ (chartGeneratorWeights Q.sliceChart i) := by
    intro y'' hy''
    induction hy'' using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨x, ⟨th, hth, h1⟩, rfl⟩ := hm
      exact ⟨sliceDerivationExtend hk hH hc th, Submodule.subset_span ⟨th, hth, sliceDerivationExtend_map hk hH hc hincl th,
        sliceDerivationExtend_adjoinedVar hk hH hc th⟩, sliceDerivationExtend_adjoinedVar hk hH hc th, fun i => by
          rw [hφ, sliceDerivationExtend_map hk hH hc hincl, h1, _root_.map_mul]; rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl, fun i => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨y1, m1, n1, e1⟩ := ha
      obtain ⟨y2, m2, n2, e2⟩ := hb
      exact ⟨y1 + y2, add_mem m1 m2, by rw [Derivation.add_apply, n1, n2, add_zero], fun i => by
        rw [Derivation.add_apply, e1, e2, Pi.add_apply, _root_.add_mul]⟩
    | smul r a _ ha =>
      obtain ⟨y1, m1, n1, e1⟩ := ha
      exact ⟨r • y1, Submodule.smul_mem _ _ m1, by rw [Derivation.smul_apply, n1, _root_.smul_zero], fun i => by
        rw [Derivation.smul_apply, e1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, _root_.mul_assoc]⟩
  obtain ⟨T', hT'm, hT'n, hT'⟩ := hdown y hmem
  have heq : ∀ i, (T - T') (φ (chartGeneratorPoints Q.sliceChart hC i)) = 0 := fun i => by rw [Derivation.sub_apply, hy, hT', sub_self]
  have hzero : T - T' = 0 := by
    refine Foliation.AllRanks.Local.Slicing.mvPowerSeries_derivation_ext _ _ (fun c => ?_) ?_
    · let ι := algebraMap (SliceCompletionWithVariable Q.sliceChart) (FractionRing (SliceCompletionWithVariable Q.sliceChart))
      have hι : Function.Injective ι := IsFractionRing.injective _ _
      haveI : CharZero Q.sliceChart.κ := charZero_of_injective_algebraMap (algebraMap k Q.sliceChart.κ).injective
      let ψ : Q.sliceChart.κ →+* FractionRing (SliceCompletionWithVariable Q.sliceChart) := ι.comp MvPowerSeries.C
      have t1 : IsTwistedDerivation ψ fun c => ι ((T - T') (MvPowerSeries.C c)) :=
        ⟨fun x y => by rw [map_add, map_add, map_add], fun x y => by
          rw [_root_.map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, _root_.map_mul, _root_.map_mul]; rfl⟩
      have t2 : IsTwistedDerivation ψ fun _ => (0 : FractionRing (SliceCompletionWithVariable Q.sliceChart)) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
      obtain ⟨hle, -⟩ := hC.κ_fin
      have hK0 : ∀ z (hz : z ∈ IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis)),
          (T - T') (MvPowerSeries.C (⟨z, hle hz⟩ : Q.sliceChart.κ)) = 0 := by
        intro z hz
        induction hz using IntermediateField.adjoin_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          rw [← hφc]; exact heq (.inl j)
        | algebraMap r =>
          have := (T - T').map_algebraMap r
          rwa [MvPowerSeries.algebraMap_apply] at this
        | add x y hx hy h1 h2 =>
          rw [show (⟨x + y, _⟩ : Q.sliceChart.κ) = ⟨x, hle hx⟩ + ⟨y, hle hy⟩ from rfl, map_add, map_add, h1, h2, add_zero]
        | inv x hx h1 =>
          by_cases hx0 : x = 0
          · subst hx0
            rw [show (⟨0⁻¹, _⟩ : Q.sliceChart.κ) = 0 from Subtype.ext inv_zero, map_zero, map_zero]
          · refine (T - T').leibniz_of_mul_eq_one (a := MvPowerSeries.C (⟨x⁻¹, _⟩ : Q.sliceChart.κ))
              (b := MvPowerSeries.C (⟨x, hle hx⟩ : Q.sliceChart.κ)) ?_ |>.trans (by rw [h1, _root_.smul_zero])
            rw [← _root_.map_mul, ← _root_.map_one (MvPowerSeries.C (σ := Option (ChartVars Q.sliceChart)) (R := Q.sliceChart.κ))]
            exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
        | mul x y hx hy h1 h2 =>
          rw [show (⟨x * y, _⟩ : Q.sliceChart.κ) = ⟨x, hle hx⟩ * ⟨y, hle hy⟩ from rfl, _root_.map_mul, Derivation.leibniz, h1, h2,
            _root_.smul_zero, _root_.smul_zero, add_zero]
      obtain ⟨p, hp0, hp⟩ := isAlgebraic_of_mem_coeffField_of_isChart Q.sliceChart hC c.2
      let j := (IntermediateField.inclusion hle).toRingHom
      have := twistedDerivation_eq_of_isAlgebraic (ψ.injective) t1 t2 c (p.map j) ((Polynomial.map_ne_zero_iff j.injective).2 hp0)
        (Subtype.ext (by
          rw [Polynomial.eval_map]
          exact (Polynomial.hom_eval₂ p j Q.sliceChart.κ.val.toRingHom c).trans hp))
        fun m => by rw [Polynomial.coeff_map]; exact (congrArg ι (hK0 _ (p.coeff m).2)).trans (map_zero ι)
      exact hι (this.trans (map_zero ι).symm)
    · rintro (_ | v)
      · rw [Derivation.sub_apply, hnone, hT'n, sub_self]; rfl
      · rw [← hφv]; exact heq (.inr v)
  rw [sub_eq_zero.1 hzero]
  exact hT'm

end Foliation.AllRanks.Local.Slicing
