import Foliation.AllRanks.Local.Slicing.TransportedFieldMeromorphicMultiple
import Foliation.AllRanks.Local.LieAlgebroid.FoliationBasisDegreeZero

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section LA

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coeff_mem_of_linearIndependent_over_subfield (L : IntermediateField k E) {m N : ℕ} (v : Fin m → Fin N → E) (hv : ∀ j i, v j i ∈ L)
    (hind : ∀ f : Fin m → E, (∀ j, f j ∈ L) → (∀ i, ∑ j, f j * v j i = 0) → ∀ j, f j = 0)
    (u : Fin N → E) (hu : ∀ i, u i ∈ L) (e : Fin m → E) (he : ∀ i, u i = ∑ j, e j * v j i) : ∀ j, e j ∈ L := by
  classical
  let v' : Fin m → (Fin N → L) := fun j i => ⟨v j i, hv j i⟩
  have hli : LinearIndependent L v' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := hind (fun j => (g j : E)) (fun j => (g j).2) (fun i => by
      have := congrArg (fun w : Fin N → L => ((w i : L) : E)) hg
      simpa [v', Finset.sum_apply] using this)
    exact Subtype.ext (h j)
  let b := Module.Basis.span hli
  intro k0
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.coord k0)
  have hgv : ∀ j, g (v' j) = if j = k0 then 1 else 0 := by
    intro j
    have h1 : g (v' j) = b.coord k0 (b j) := by
      rw [← hg]; simp [b, Module.Basis.span_apply]
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let u' : Fin N → L := fun i => ⟨u i, hu i⟩
  have hgu : ((g u' : L) : E) = e k0 := by
    rw [LinearMap.pi_apply_eq_sum_univ g u']
    simp only [smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul]
    have e1 : ∀ i, ((u' i : L) : E) = ∑ j, e j * v j i := fun i => he i
    simp_rw [e1, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ i, e j * v j i * ((g fun l => if i = l then (1 : L) else 0 : L) : E) = e j * ((g (v' j) : L) : E) := by
      intro j
      rw [LinearMap.pi_apply_eq_sum_univ g (v' j)]
      simp only [smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = e j * (v j i * _)
      ring
    simp_rw [e2, hgv]
    rw [Finset.sum_eq_single k0 (fun j _ hj => by rw [if_neg hj]; simp) (by simp)]
    simp
  rw [← hgu]; exact (g u').2

end LA

section TwDer

variable {k EH : Type u} [Field k] [CharZero k] [Field EH] [Algebra k EH]

theorem twistedDerivation_eq_zero_of_kills_generators (κ : IntermediateField k EH) (O : Subalgebra k EH) {V : Type*} (y : V → O)
    (hH : IsHenselizationAtOrigin κ O y) {d : ℕ} (tt : Fin d → O)
    (halg : ∀ c ∈ κ, IsAlgebraic (Algebra.adjoin k (Set.range fun j => ((tt j : O) : EH))) c)
    (Y : O → EH) (hY : IsTwistedDerivation O.val.toRingHom Y) (hk : ∀ c : k, Y (algebraMap k O c) = 0)
    (ht : ∀ j, Y (tt j) = 0) (hy : ∀ v, Y (y v) = 0) : ∀ z, Y z = 0 := by
  obtain ⟨hkO, hHL, hym, -, hUP⟩ := hH
  letI : HenselianLocalRing O := hHL
  haveI hAL : IsLocalRing O := hHL.toIsLocalRing
  set S := Algebra.adjoin k (Set.range fun j => ((tt j : O) : EH))
  have hSO : S ≤ O := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨j, rfl⟩; exact (tt j).2
  have hY1 : Y 1 = 0 := by
    have h := hY.map_mul 1 1
    simp only [_root_.mul_one, map_one, _root_.one_mul] at h
    linear_combination -h
  have hYS : ∀ s (hs : s ∈ S), Y ⟨s, hSO hs⟩ = 0 := by
    intro s hs
    refine Algebra.adjoin_induction (hx := hs) (p := fun s hs => Y ⟨s, hSO hs⟩ = 0) ?_ ?_ ?_ ?_
    · rintro _ ⟨j, rfl⟩; exact ht j
    · intro r; exact hk r
    · intro a b ha hb h1 h2
      have : (⟨a + b, hSO (S.add_mem ha hb)⟩ : O) = ⟨a, hSO ha⟩ + ⟨b, hSO hb⟩ := rfl
      rw [this, hY.map_add, h1, h2, add_zero]
    · intro a b ha hb h1 h2
      have : (⟨a * b, hSO (S.mul_mem ha hb)⟩ : O) = ⟨a, hSO ha⟩ * ⟨b, hSO hb⟩ := rfl
      rw [this, hY.map_mul, h1, h2, MulZeroClass.mul_zero, MulZeroClass.mul_zero, add_zero]
  have hO : CharZero O := charZero_of_injective_algebraMap (algebraMap k O).injective
  have hκ : ∀ (c : EH) (h : c ∈ κ), Y ⟨c, hkO c h⟩ = 0 := by
    intro c hc
    obtain ⟨p, hp0, hpz⟩ := halg c hc
    let q : Polynomial O := p.map (Subalgebra.inclusion hSO)
    have hinj : Function.Injective (Subalgebra.inclusion hSO) := Subalgebra.inclusion_injective hSO
    have hq0 : q ≠ 0 := fun h => hp0 ((Polynomial.map_eq_zero_iff hinj).1 h)
    have hqz : q.eval ⟨c, hkO c hc⟩ = 0 := by
      have hc' : (O.val.toRingHom : O →+* EH).comp (Subalgebra.inclusion hSO : S →+* O) = algebraMap S EH := by
        ext; rfl
      apply Subtype.val_injective
      show O.val.toRingHom (q.eval _) = O.val.toRingHom 0
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, hc', map_zero]
      simpa [Polynomial.aeval_def] using hpz
    have h2 : IsTwistedDerivation O.val.toRingHom (fun _ : O => (0 : EH)) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    have := twistedDerivation_eq_of_isAlgebraic (L := EH) (φ := O.val.toRingHom) Subtype.val_injective hY h2
      ⟨c, hkO c hc⟩ q hq0 hqz (fun n => by
        show Y (q.coeff n) = 0
        rw [Polynomial.coeff_map]
        exact hYS _ (p.coeff n).2)
    exact this
  letI : Module Oᵐᵒᵖ EH := Module.compHom EH ((RingEquiv.toOpposite O).symm : Oᵐᵒᵖ →+* O)
  have : IsCentralScalar O EH := ⟨fun _ _ => rfl⟩
  let kapO : κ →+* O :=
    { toFun := fun c => ⟨c, hkO c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI aB : Algebra κ (TrivSqZeroExt O EH) := ((TrivSqZeroExt.inlHom O EH).comp kapO).toAlgebra
  have hB : HenselianLocalRing (TrivSqZeroExt O EH) := trivSqZeroExt_henselianLocalRing
  have hmem : ∀ (x : TrivSqZeroExt O EH), x.fst ∈ maximalIdeal O → x ∈ maximalIdeal (TrivSqZeroExt O EH) := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]; exact (mem_maximalIdeal _).mp hx
  have hYmul : ∀ a b : O, Y (a * b) = (a : EH) * Y b + (b : EH) * Y a := fun a b => hY.map_mul a b
  let ψ1 : O →+* TrivSqZeroExt O EH :=
    { toFun := fun z => TrivSqZeroExt.inl z + TrivSqZeroExt.inr (Y z)
      map_one' := by ext <;> simp [hY1]
      map_mul' := fun a b => by
        ext
        · simp
        · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, zero_add, hYmul]
          rfl
      map_zero' := by ext <;> simp [hY.map_zero]
      map_add' := fun a b => by ext <;> simp [hY.map_add, add_left_comm, add_assoc] }
  have hψ1 : ∀ z, ψ1 z = TrivSqZeroExt.inl z + TrivSqZeroExt.inr (Y z) := fun z => rfl
  obtain ⟨ψ, -, huniq⟩ := hUP (TrivSqZeroExt O EH) (fun v => TrivSqZeroExt.inl (y v))
    (fun v => hmem _ (by simpa using hym v))
  have e1 : ψ1 = ψ := huniq ψ1 ⟨fun c h => by
      rw [hψ1, hκ c c.2, TrivSqZeroExt.inr_zero, add_zero]; rfl,
    fun v => by rw [hψ1, hy v, TrivSqZeroExt.inr_zero, add_zero]⟩
  have e2 : (TrivSqZeroExt.inlHom O EH) = ψ := huniq _ ⟨fun c h => rfl, fun v => rfl⟩
  intro z
  have h1 : (ψ1 z).snd = Y z := by simp [ψ1]
  rw [← h1, e1, ← e2]
  simp

end TwDer

section Q

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P) {A : Subalgebra k E} {ι : A →ₐ[k] SliceCompletionWithVariable Q.sliceChart}

theorem isLiftedChartFractionImage_add {w w' : E} {x x' : Q.ExtendedFractionField} (h : Q.IsLiftedChartFractionImage ι w x) (h' : Q.IsLiftedChartFractionImage ι w' x') : Q.IsLiftedChartFractionImage ι (w + w') (x + x') := by
  obtain ⟨a, b, hb, rfl, hab⟩ := h
  obtain ⟨a', b', hb', rfl, hab'⟩ := h'
  refine ⟨a * b' + a' * b, b * b', by simpa using mul_ne_zero hb hb', ?_, ?_⟩
  · push_cast; rw [div_add_div _ _ hb hb']; ring
  · let ψ : A →+* Q.ExtendedFractionField :=
      (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).comp ι.toRingHom
    change ψ a = ψ b * x at hab
    change ψ a' = ψ b' * x' at hab'
    change ψ (a * b' + a' * b) = ψ (b * b') * (x + x')
    rw [ψ.map_add, ψ.map_mul, ψ.map_mul, ψ.map_mul, hab, hab']
    ring

theorem isLiftedChartFractionImage_mul {w w' : E} {x x' : Q.ExtendedFractionField} (h : Q.IsLiftedChartFractionImage ι w x) (h' : Q.IsLiftedChartFractionImage ι w' x') : Q.IsLiftedChartFractionImage ι (w * w') (x * x') := by
  obtain ⟨a, b, hb, rfl, hab⟩ := h
  obtain ⟨a', b', hb', rfl, hab'⟩ := h'
  refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_, ?_⟩
  · push_cast; rw [div_mul_div_comm]
  · simp only [map_mul, hab, hab']; ring

theorem isLiftedChartFractionImage_self (z : A) : Q.IsLiftedChartFractionImage ι (z : E) (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι z)) :=
  ⟨z, 1, one_ne_zero, by simp, by simp⟩

theorem isLiftedChartFractionImage_zero : Q.IsLiftedChartFractionImage ι (0 : E) (0 : Q.ExtendedFractionField) := ⟨0, 1, one_ne_zero, by simp, by simp⟩

theorem isLiftedChartFractionImage_sum {J : Type*} (s : Finset J) (w : J → E) (x : J → Q.ExtendedFractionField) (h : ∀ j ∈ s, Q.IsLiftedChartFractionImage ι (w j) (x j)) :
    Q.IsLiftedChartFractionImage ι (∑ j ∈ s, w j) (∑ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLiftedChartFractionImage_zero Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isLiftedChartFractionImage_add Q (h a (Finset.mem_insert_self a s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem forall_isAlgebraic_coeffField_of_isChart {D' : UniformizationData k Ω E} (C : RationalChart D') (hC : C.IsChart) :
    ∀ c ∈ C.κ, IsAlgebraic (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) c := by
  obtain ⟨h, hfin⟩ := hC.κ_fin
  intro c hc
  have h1 : IsAlgebraic (IntermediateField.adjoin k (Set.range C.transcendenceBasis))
      (⟨c, hc⟩ : IntermediateField.extendScalars h) := Algebra.IsAlgebraic.isAlgebraic _
  exact h1.algHom (IntermediateField.val _)

theorem chartBoundary_ne_zero {D' : UniformizationData k Ω E} (C : RationalChart D') (hC : C.IsChart) (b : Fin C.r ⊕ Fin D'.numBoundary) :
    ((C.boundary b : C.R) : E) ≠ 0 := by
  rcases b with i | i
  · exact hensOrigin_var_ne_zero C.κ C.R C.vars hC.isHenselizationAtOrigin (.inl i)
  · exact hensOrigin_var_ne_zero C.κ C.R C.vars hC.isHenselizationAtOrigin (.inr (.inl i))

set_option maxHeartbeats 8000000 in

set_option synthInstance.maxHeartbeats 400000 in
theorem extension_mem_span_transportedFields {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}
    {κ' : IntermediateField k E} {yv : Q.LiftedChartVars → A} {tE : Fin Q.sliceChart.d → A}
    (hNC : Q.IsLiftedChart newF ttF κ' A ι yv tE)
    (hA : ∀ θ ∈ P.chartFoliationLogDerivations, ∃ θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous θb ∧ ∀ z : A, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z)))
    {J : Type*} [Fintype J] (bd : J → A) (hbd : ∀ b, (bd b : E) ≠ 0)
    (ext : Derivation k A A → Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) (hext : ∀ X a, ext X (ι a) = ι (X a))
    (X : Derivation k A A) (hX : X ∈ logFoliationOn D.K D.F A bd) :
    (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext X) ∈ Submodule.span Q.ExtendedFractionField
      {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧ ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : A, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} := by
  classical
  obtain ⟨hP, -, -, -, -, -, -, -, -, -, -, -⟩ := postHolds_components Q hQ
  have hv := hP.1.satisfiesConditionsWithoutDensity
  have hvB : D.IsValidWithoutGoodOrDensity n ρ := hv.toIsValidWithoutGoodOrDensity
  haveI : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  have hRat := hP.1.isOfRationalType
  obtain ⟨-, hιinj, -, -, -, -, hκm, halg, -, hH, -, -, -⟩ := id hNC
  set θj := fun j : Fin ρ => LieAlgebroid.foliationBasisDerivation hvB j with hθj

  have hKR : D.K ≤ IntermediateField.adjoin k (P.chart.R : Set E) := by
    intro x hx
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hv.K_eq_fractions x hx
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ (hRat.1.A_subset_R ⟨a, ha⟩))
      (IntermediateField.subset_adjoin k _ (hRat.1.A_subset_R ⟨b, hb⟩))
  have ha : ∀ j, ∃ c ∈ P.chart.R, c ≠ 0 ∧ c • θj j ∈ P.chartFoliationLogDerivations := by
    intro j
    have hθR := derivation_mem_fractionField_of_algebraic P.chart.R D.K hKR (θj j) (LieAlgebroid.foliationBasisDerivation_mem_K hvB j)
      (fun z _ => Algebra.IsAlgebraic.isAlgebraic (R := D.K) z)
    obtain ⟨c, hcR, hc0, hcR', hclog⟩ := exists_common_denominator_derivation P.chart.κ P.chart.R P.chart.vars hRat.1.isHenselizationAtOrigin P.chart.transcendenceBasis
      hRat.1.transcendenceBasis_mem (forall_isAlgebraic_coeffField_of_isChart P.chart hRat.1) (θj j) hθR P.chart.boundary (chartBoundary_ne_zero P.chart hRat.1)
    refine ⟨c, hcR, hc0, Submodule.smul_mem _ _ (LieAlgebroid.foliationBasisDerivation_mem_extendedFoliation hvB j), hcR', fun i => ?_⟩
    exact hclog i
  choose c hcR hc0 hcTT using ha

  have hb : ∀ j, ∃ θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous θb ∧ (∀ z : A, Q.IsLiftedChartFractionImage ι ((c j • θj j) z) (θb (ι z))) ∧
      ∃ a : A, a ≠ 0 ∧ ∃ Xj ∈ logFoliationOn D.K D.F A bd, (∀ z : A, ((Xj z : A) : E) = (a : E) * (c j • θj j) z) ∧
        θb = (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι a))⁻¹ • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext Xj) := by
    intro j
    obtain ⟨θb, hθb, hI⟩ := hA _ (hcTT j)
    exact ⟨θb, hθb, hI, transportedField_eq_inv_smul_extension Q hQ hNC bd hbd ext hext _ (hcTT j) θb hθb hI⟩
  choose θb hθbm hθbI a ha0 Xj hXj hXjz hθbe using hb

  obtain ⟨-, θ, hθFE, hθX⟩ := (Submodule.mem_inf.1 hX)
  obtain ⟨e0, he0⟩ := LieAlgebroid.exists_coeffs_foliationBasisDerivation_of_mem_extendedFoliation hvB hθFE
  have hac : ∀ j, ((a j : A) : E) * c j ≠ 0 := fun j =>
    mul_ne_zero (fun h => ha0 j (Subtype.ext h)) (hc0 j)
  set e : Fin ρ → E := fun j => e0 j / (((a j : A) : E) * c j) with he
  have hXe : ∀ z : A, ((X z : A) : E) = ∑ j, e j * ((Xj j z : A) : E) := by
    intro z
    rw [← hθX z, he0, derivation_finset_sum_apply'']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hXjz, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, he, hθj]
    show _ = e0 j / (((a j : A) : E) * c j) * (((a j : A) : E) * (c j * _))
    rw [div_mul_eq_mul_div, eq_div_iff (hac j)]
    ring

  set L := IntermediateField.adjoin k (A : Set E) with hL
  set W := Fin Q.sliceChart.d ⊕ Q.LiftedChartVars
  let wv : Fin (Fintype.card W) → A := fun i => Sum.elim tE yv ((Fintype.equivFin W).symm i)
  have hAL : ∀ z : A, (z : E) ∈ L := fun z => IntermediateField.subset_adjoin k _ z.2
  have heL : ∀ j, e j ∈ L := by
    refine coeff_mem_of_linearIndependent_over_subfield L (fun j i => ((Xj j (wv i) : A) : E)) (fun j i => hAL _) ?_
      (fun i => ((X (wv i) : A) : E)) (fun i => hAL _) e (fun i => hXe _)
    intro f hfL hf0
    let Y : A → E := fun z => ∑ j, f j * ((Xj j z : A) : E)
    have hY : IsTwistedDerivation A.val.toRingHom Y := by
      refine ⟨fun z w => ?_, fun z w => ?_⟩
      · simp only [Y, map_add, Subalgebra.coe_add, _root_.mul_add, Finset.sum_add_distrib]
      · simp only [Y, Derivation.leibniz, smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul, _root_.mul_add,
          Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_) <;>
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] <;> ring
    have hYk : ∀ c : k, Y (algebraMap k A c) = 0 := fun c => by simp [Y, Derivation.map_algebraMap]
    have hYw : ∀ i, Y (wv i) = 0 := fun i => hf0 i
    have hYt : ∀ j, Y (tE j) = 0 := fun j => by
      have := hYw (Fintype.equivFin W (.inl j))
      simpa [wv] using this
    have hYy : ∀ v, Y (yv v) = 0 := fun v => by
      have := hYw (Fintype.equivFin W (.inr v))
      simpa [wv] using this
    have halg' : ∀ c ∈ κ', IsAlgebraic (Algebra.adjoin k (Set.range fun j => ((tE j : A) : E))) c :=
      fun c hc => (halg ⟨c, hκm c hc⟩).1 hc
    have hY0 := twistedDerivation_eq_zero_of_kills_generators κ' A yv hH tE halg' Y hY hYk hYt hYy
    set Δ : Derivation k E E := ∑ j, (f j * (((a j : A) : E) * c j)) • θj j with hΔ
    have hΔA : ∀ z : A, Δ z = 0 := by
      intro z
      rw [← hY0 z, hΔ, derivation_finset_sum_apply'']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul, hXjz, Derivation.smul_apply, smul_eq_mul]
      ring
    obtain ⟨hRle, -⟩ := id hNC
    have hΔK : ∀ x ∈ D.K, Δ x = (0 : Derivation k E E) x := by
      intro x hx
      obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hv.K_eq_fractions x hx
      have hpA : p ∈ A := hRle (hRat.1.A_subset_R ⟨p, hp⟩)
      have hqA : q ∈ A := hRle (hRat.1.A_subset_R ⟨q, hq⟩)
      have h1 : Δ (p / q * q) = Δ p := by rw [div_mul_cancel₀ _ hq0]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hΔA ⟨q, hqA⟩, hΔA ⟨p, hpA⟩, MulZeroClass.mul_zero, zero_add] at h1
      rw [Derivation.zero_apply]
      exact (mul_eq_zero.mp h1).resolve_left hq0
    have hΔ0 : Δ = 0 := LieAlgebroid.derivation_eq_of_eqOn_K hvB hΔK
    have := LieAlgebroid.foliationBasisDerivation_independent hvB (fun j => f j * (((a j : A) : E) * c j)) hΔ0
    intro j
    exact (mul_eq_zero.mp (this j)).resolve_right (hac j)

  have hfr : ∀ j, ∃ p ∈ A, ∃ q ∈ A, q ≠ 0 ∧ e j * q = p := fun j => exists_den_of_mem_adjoin A (heL j)
  choose p hp q hq hq0 hpq using hfr
  have hιq : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι ⟨q j, hq j⟩) ≠ 0 := by
    intro j h
    have h1 : ι ⟨q j, hq j⟩ = 0 := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (by rw [h, map_zero])
    have h2 : (⟨q j, hq j⟩ : A) = 0 := hιinj (by rw [h1, map_zero])
    exact hq0 j (congrArg Subtype.val h2)
  set x : Fin ρ → Q.ExtendedFractionField := fun j => algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι ⟨p j, hp j⟩) /
    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι ⟨q j, hq j⟩)
  have hex : ∀ j, Q.IsLiftedChartFractionImage ι (e j) (x j) := fun j =>
    ⟨⟨p j, hp j⟩, ⟨q j, hq j⟩, hq0 j, (eq_div_of_mul_eq (hq0 j) (hpq j)), by rw [mul_div_cancel₀ _ (hιq j)]⟩

  have hM : ∀ Y : Derivation k A A, HasCommonDenominator ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext Y)) := fun Y =>
    ⟨1, one_ne_zero, fun w => ⟨ext Y w, by simp⟩⟩
  have hT : (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext X) =
      ∑ j, x j • (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext (Xj j)) := by
    refine derivation_eq_of_isLiftedChartFractionImage Q hNC (fun z => ((X z : A) : E)) _ _ (hM X)
      (hasCommonDenominator_sum Finset.univ _ fun j _ => (hM (Xj j)).smul _) (fun z => ?_) (fun z => ?_)
    · show Q.IsLiftedChartFractionImage ι _ (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ext X (ι z)))
      rw [hext]; exact isLiftedChartFractionImage_self Q (X z)
    · rw [derivation_finset_sum_apply'', hXe z]
      refine isLiftedChartFractionImage_sum Q Finset.univ _ _ fun j _ => ?_
      rw [Derivation.smul_apply, smul_eq_mul]
      show Q.IsLiftedChartFractionImage ι _ (x j * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ext (Xj j) (ι z)))
      rw [hext]
      exact isLiftedChartFractionImage_mul Q (hex j) (isLiftedChartFractionImage_self Q _)
  have hια : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (a j)) ≠ 0 := by
    intro j h
    have h1 : ι (a j) = 0 := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (by rw [h, map_zero])
    exact ha0 j (hιinj (by rw [h1, map_zero]))
  have hXjb : ∀ j, (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer (ext (Xj j)) =
      algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ι (a j)) • θb j := by
    intro j
    rw [hθbe j, smul_smul, mul_inv_cancel₀ (hια j), one_smul]
  rw [hT]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [hXjb j]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hθbm j, _, hcTT j, hθbI j⟩)

end Q

end Foliation.AllRanks.Local.Slicing
