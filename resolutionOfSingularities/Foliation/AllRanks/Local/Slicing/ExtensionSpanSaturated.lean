import Foliation.AllRanks.Local.Slicing.SaturatedLatticeFlatBaseChange
import Foliation.AllRanks.Local.Slicing.NewChartGGFromExtensionSpan
import Foliation.AllRanks.Local.Slicing.ChartDerivationCommonDenominator
import Foliation.AllRanks.Local.Slicing.TransportedFieldMeromorphicMultiple

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P) {n ρ : ℕ}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mem_span_newChartExtensions_of_smul_mem (_hQ : Q.IsAdmissible n ρ) {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField} {κ' : IntermediateField k E}
    {A : Subalgebra k E} {ι : A →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → A} {tE : Fin Q.sliceChart.d → A}
    (hNC : Q.IsLiftedChart newF ttF κ' A ι yv tE)
    (hgen : Ideal.span (Set.range fun v => ι (yv v)) = varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ) {J : Type*} [Fintype J]
    (bd : J → A) (hbd : ∀ b, ∃ v, bd b = yv v) (ext : Derivation k A A → Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart))
    (hext : ∀ X a, ext X (ι a) = ι (X a)) (T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart))
    (hlog : ∀ b, T (ι (bd b)) ∈ Ideal.span {ι (bd b)}) (h : SliceCompletionWithVariable Q.sliceChart) (h0 : h ≠ 0)
    (hT : h • T ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F A bd : Set (Derivation k A A)))) :
    T ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F A bd : Set (Derivation k A A))) := by
  classical
  obtain ⟨-, hinj, -, -, -, halgR, hκm, halg, -, hH, hdense, -, -⟩ := hNC
  haveI hreg : IsRegularLocalRing A := isRegularLocalRing_hensOrigin hH
  have h2 : ∀ f n, ∃ z, f - ι z ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ n := fun f n => hdense f n
  have h1 : ∀ z n, ι.toRingHom z ∈ varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ^ n ↔ z ∈ maximalIdeal A ^ n := by
    letI : Algebra κ' A := (coeffFieldToRingHom hH.1).toAlgebra
    obtain ⟨hHL, hym, hspan, hUP⟩ := isHenselizationAtOrigin_of_isHenselizationAtOrigin hH
    haveI := charZero_coeffField (κ := κ')
    obtain ⟨φ0, -, -⟩ := hUP κ' (fun _ => (0 : κ')) (fun _ => Ideal.zero_mem _)
    intro z n
    constructor
    · exact mem_maximalIdeal_pow_of_map_mem_pow ι.toRingHom φ0 hym hspan (sumSumOptionEquivOptionSum (Fin Q.sliceChart.r) (Fin D.numBoundary) (Fin Q.sliceChart.c)) hgen z n
    · intro hz
      have hle : maximalIdeal A ≤ Ideal.comap ι.toRingHom (varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ) := by
        rw [← hspan, Ideal.span_le]; rintro _ ⟨v, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap]
        show ι (yv v) ∈ _
        rw [← hgen]; exact Ideal.subset_span ⟨v, rfl⟩
      exact (le_trans (Ideal.pow_right_mono hle n) (Ideal.le_comap_pow _ n)) hz
  letI : Algebra A (SliceCompletionWithVariable Q.sliceChart) := ι.toRingHom.toAlgebra
  haveI : Module.Flat A (SliceCompletionWithVariable Q.sliceChart) := powerSeries_flat_of_dense ι.toRingHom h1 h2
  let pt : Fin Q.sliceChart.d ⊕ Q.LiftedChartVars → A := Sum.elim tE yv
  let wt : Fin Q.sliceChart.d ⊕ Q.LiftedChartVars → A := Sum.elim (fun _ => 1) fun v => if ∃ b, bd b = yv v then yv v else 1
  have hw0 : ∀ i, ι (wt i) ≠ 0 := by
    rintro (j | v)
    · simp [wt]
    · intro hz
      have : wt (.inr v) = 0 := hinj (hz.trans (map_zero ι).symm)
      simp only [wt, Sum.elim_inr] at this
      split_ifs at this
      · exact hensOrigin_var_ne_zero κ' A yv hH v (congrArg Subtype.val this)
      · exact one_ne_zero this
  have hco : ∀ {B : Type u} [CommRing B] (f : A →+* B) (Θ : B → B), (∀ b, Θ (f (bd b)) ∈ Ideal.span {f (bd b)}) →
      ∀ i, ∃ w, Θ (f (pt i)) = w * f (wt i) := by
    intro B _ f Θ hl i
    rcases i with j | v
    · exact ⟨_, (_root_.mul_one _).symm.trans (congrArg _ (map_one f).symm)⟩
    · by_cases hv : ∃ b, bd b = yv v
      · obtain ⟨b, hb⟩ := id hv
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hl b)
        exact ⟨w, by simp only [pt, wt, Sum.elim_inr, if_pos hv]; rw [← hb, hw]⟩
      · exact ⟨Θ (f (yv v)), by simp only [pt, wt, Sum.elim_inr, if_neg hv, map_one, _root_.mul_one]⟩
  let e := Fintype.equivFin (Fin Q.sliceChart.d ⊕ Q.LiftedChartVars)
  let L : Submodule A (Fin (Fintype.card (Fin Q.sliceChart.d ⊕ Q.LiftedChartVars)) → A) :=
    { carrier := {x | ∃ th ∈ logFoliationOn D.K D.F A bd, ∀ i, th (pt i) = x (e i) * wt i}
      add_mem' := by
        rintro x y ⟨a, ha, h1⟩ ⟨b, hb, h2⟩
        exact ⟨a + b, add_mem ha hb, fun i => by rw [Derivation.add_apply, h1, h2, Pi.add_apply, _root_.add_mul]⟩
      zero_mem' := ⟨0, zero_mem _, fun i => by simp⟩
      smul_mem' := by
        rintro c x ⟨a, ha, h1⟩
        exact ⟨c • a, Submodule.smul_mem _ _ ha, fun i => by
          rw [Derivation.smul_apply, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, _root_.mul_assoc]⟩ }
  have hsat : ∀ a : A, a ≠ 0 → ∀ x, a • x ∈ L → x ∈ L := by
    rintro a ha x ⟨th, hth, h1⟩
    obtain ⟨-, θ, hθ, hres⟩ := Submodule.mem_inf.1 hth
    have ha0 : (a : E) ≠ 0 := fun h => ha (Subtype.ext h)
    have hval : ∀ i, ((a : E)⁻¹ • θ) (pt i) = ((x (e i) * wt i : A) : E) := fun i => by
      rw [Derivation.smul_apply, hres, h1, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      push_cast
      rw [_root_.mul_assoc, ← _root_.mul_assoc, inv_mul_cancel₀ ha0, _root_.one_mul]
    have hsub : ∀ x ∈ Algebra.adjoin k (Set.range fun j => ((tE j : A) : E)),
        x ∈ IntermediateField.adjoin k (Set.range fun j => ((tE j : A) : E)) :=
      fun x hx => IntermediateField.algebra_adjoin_le_adjoin k _ hx
    have hR : ∀ z ∈ A, ((a : E)⁻¹ • θ) z ∈ A :=
      derivation_mapsTo_hensOrigin κ' A yv hH (fun j => (tE j : E))
        (fun j => (halg (tE j)).2 (isAlgebraic_algebraMap (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ :
          Algebra.adjoin k (Set.range fun j => ((tE j : A) : E)))))
        (fun c hc => isAlgebraic_intermediateField_of_subalgebra hsub ((halg ⟨c, hκm c hc⟩).1 hc)) _
        (fun j => hval (.inl j) ▸ SetLike.coe_mem _) fun v => hval (.inr v) ▸ SetLike.coe_mem _
    let th' : Derivation k A A := Derivation.mk'
      { toFun := fun z => ⟨_, hR z z.2⟩
        map_add' := fun x y => Subtype.ext (map_add ((a : E)⁻¹ • θ) _ _)
        map_smul' := fun c x => Subtype.ext (((a : E)⁻¹ • θ).map_smul c _) }
      fun x y => Subtype.ext (((a : E)⁻¹ • θ).leibniz _ _)
    have hth' : ∀ i, th' (pt i) = x (e i) * wt i := fun i => Subtype.ext (hval i)
    refine ⟨th', Submodule.mem_inf.2 ⟨fun b => ?_, _, Submodule.smul_mem _ _ hθ, fun _ => rfl⟩, hth'⟩
    obtain ⟨v, hv⟩ := hbd b
    have := hth' (.inr v)
    simp only [pt, wt, Sum.elim_inr, if_pos (⟨b, hv⟩ : ∃ b, bd b = yv v)] at this
    rw [hv]
    exact Ideal.mem_span_singleton'.2 ⟨_, this.symm⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin (Fintype.card (Fin Q.sliceChart.d ⊕ Q.LiftedChartVars)) → SliceCompletionWithVariable Q.sliceChart,
      ∀ i, T (ι (pt i)) = y (e i) * ι (wt i) := by
    choose w hw using hco ι.toRingHom T hlog
    exact ⟨fun j => w (e.symm j), fun i => by simp only [Equiv.symm_apply_apply]; exact hw i⟩
  have hup : ∀ T' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F A bd : Set (Derivation k A A))),
      ∃ y' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) ((fun x i => algebraMap A (SliceCompletionWithVariable Q.sliceChart) (x i)) ''
        (L : Set (Fin (Fintype.card (Fin Q.sliceChart.d ⊕ Q.LiftedChartVars)) → A))), ∀ i, T' (ι (pt i)) = y' (e i) * ι (wt i) := by
    intro T' hT'
    induction hT' using Submodule.span_induction with
    | mem T' hm =>
      obtain ⟨th, hth, rfl⟩ := hm
      choose w hw using hco (RingHom.id A) th (Submodule.mem_inf.1 hth).1
      exact ⟨_, Submodule.subset_span ⟨fun j => w (e.symm j), ⟨th, hth, fun i => by
        simp only [Equiv.symm_apply_apply]; exact hw i⟩, rfl⟩, fun i => by
          simp only [Equiv.symm_apply_apply]
          rw [hext, show th (pt i) = w i * wt i from hw i, map_mul]; rfl⟩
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
  have hmem := mem_span_map_of_smul_mem_of_saturated_of_flat (A0 := A) hinj L hsat y h h0 (hyy ▸ hy'm)
  have hdown : ∀ y'' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) ((fun x i => algebraMap A (SliceCompletionWithVariable Q.sliceChart) (x i)) ''
      (L : Set (Fin (Fintype.card (Fin Q.sliceChart.d ⊕ Q.LiftedChartVars)) → A))),
      ∃ T' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F A bd : Set (Derivation k A A))),
        ∀ i, T' (ι (pt i)) = y'' (e i) * ι (wt i) := by
    intro y'' hy''
    induction hy'' using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨x, ⟨th, hth, h1⟩, rfl⟩ := hm
      exact ⟨ext th, Submodule.subset_span ⟨th, hth, rfl⟩, fun i => by rw [hext, h1, map_mul]; rfl⟩
    | zero => exact ⟨0, zero_mem _, fun i => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨y1, m1, e1⟩ := ha
      obtain ⟨y2, m2, e2⟩ := hb
      exact ⟨y1 + y2, add_mem m1 m2, fun i => by rw [Derivation.add_apply, e1, e2, Pi.add_apply, _root_.add_mul]⟩
    | smul r a _ ha =>
      obtain ⟨y1, m1, e1⟩ := ha
      exact ⟨r • y1, Submodule.smul_mem _ _ m1, fun i => by
        rw [Derivation.smul_apply, e1, Pi.smul_apply, smul_eq_mul, smul_eq_mul, _root_.mul_assoc]⟩
  obtain ⟨T', hT'm, hT'⟩ := hdown y hmem
  have heq : ∀ i, (T - T') (ι (pt i)) = 0 := fun i => by rw [Derivation.sub_apply, hy, hT', sub_self]
  have hzero : T - T' = 0 := by
    refine powerSeries_derivation_ext_of_eq_on_map (φ := ι) (h2 := h2) h1 _ _ fun a => ?_
    let j := algebraMap (SliceCompletionWithVariable Q.sliceChart) (FractionRing (SliceCompletionWithVariable Q.sliceChart))
    have hj : Function.Injective j := IsFractionRing.injective _ _
    haveI : CharZero (SliceCompletionWithVariable Q.sliceChart) := charZero_of_injective_algebraMap (algebraMap k (SliceCompletionWithVariable Q.sliceChart)).injective
    have t1 : IsTwistedDerivation j fun c => j ((T - T') c) :=
      ⟨fun x y => by rw [map_add, map_add], fun x y => by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]⟩
    have t2 : IsTwistedDerivation j fun _ => (0 : FractionRing (SliceCompletionWithVariable Q.sliceChart)) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    have hK0 : ∀ z ∈ Algebra.adjoin k (Set.range (fun j => ι (tE j)) ∪ Set.range (fun v => ι (yv v))),
        (T - T') z = 0 := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩ | ⟨v, rfl⟩
        · exact heq (.inl j)
        · exact heq (.inr v)
      | algebraMap r => exact (T - T').map_algebraMap r
      | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
      | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]
    obtain ⟨p, hp0, hp⟩ := (halgR (ι a)).1 ⟨a, rfl⟩
    have := twistedDerivation_eq_of_isAlgebraic hj t1 t2 (ι a) (p.map (algebraMap _ _))
      ((Polynomial.map_ne_zero_iff Subtype.val_injective).2 hp0) (by rw [Polynomial.eval_map]; exact hp)
      fun m => by rw [Polynomial.coeff_map]; exact (congrArg j (hK0 _ (p.coeff m).2)).trans (map_zero j)
    exact hj (this.trans (map_zero j).symm)
  rw [sub_eq_zero.1 hzero]
  exact hT'm

end Foliation.AllRanks.Local.Slicing
