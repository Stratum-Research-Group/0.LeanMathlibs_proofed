import Foliation.AllRanks.Local.Slicing.SecondGradingPartialResults
import Foliation.AllRanks.Local.Slicing.KummerStandardEtale
import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationSubalgebras
import Foliation.CodimOne.Local.HenselizationAtOriginRegular
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Algebra IndEtale

section Basic

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (C : RationalChart D)

abbrev adjoinRootsSubalgebra : Subalgebra k E :=
  ((IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (chartBoundary C))).restrictScalars k).toSubalgebra

def InterAdjoinRootsIsLocal : Prop :=
  ∃ M : Ideal (Statement.RationalCharts.kummerNormalization D.K (chartIntersectBase C) (chartBoundaryFin C) C.chartRootOrder), M.IsMaximal ∧
    C.R ⊓ adjoinRootsSubalgebra C = localizationAt (Statement.RationalCharts.kummerNormalization D.K (chartIntersectBase C) (chartBoundaryFin C) C.chartRootOrder) M

theorem div_mem_of_isIntegral_of_isIntegrallyClosed {L : Type*} [Field L] [Algebra k L] (S : Subalgebra k L)
    [IsIntegrallyClosed S] {a b : L} (ha : a ∈ S) (hb : b ∈ S) (hint : IsIntegral S (a / b)) :
    a / b ∈ S := by
  let g : S →ₐ[S] L := Algebra.ofId S L
  have hg : Function.Injective g := fun x y h => Subtype.ext h
  let φ : FractionRing S →ₐ[S] L := IsFractionRing.liftAlgHom (K := FractionRing S) hg
  have hφ : φ (algebraMap S (FractionRing S) ⟨a, ha⟩ / algebraMap S (FractionRing S) ⟨b, hb⟩) = a / b := by
    rw [map_div₀, φ.commutes, φ.commutes]; rfl
  have hx : IsIntegral S (algebraMap S (FractionRing S) ⟨a, ha⟩ / algebraMap S (FractionRing S) ⟨b, hb⟩) :=
    (isIntegral_algHom_iff φ φ.toRingHom.injective).1 (by rw [hφ]; exact hint)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
  rw [← hφ, ← hy, φ.commutes]
  exact y.2

theorem isIntegral_of_subalgebra_le {S T : Subalgebra k E} (h : S ≤ T) {z : E} (hz : IsIntegral S z) : IsIntegral T z := by
  letI : Algebra S T := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower S T E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hz.tower_top

theorem chartRing_isRegularLocalRing (hH : IsHenselizationAtOrigin C.κ C.R C.vars) : IsRegularLocalRing C.R := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let kapR : C.κ →+* C.R :=
    { toFun := fun c => ⟨c, hk c c.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  letI : Algebra C.κ C.R := kapR.toAlgebra
  haveI : CharZero C.κ := charZero_of_injective_algebraMap (algebraMap k C.κ).injective
  have hHA : CodimOne.Local.Statement.IsHenselizationAtOrigin C.κ C.R C.vars := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : C.R →+* B => g z) this
  exact CodimOne.Local.isRegularLocalRing_of_isHenselizationAtOrigin C.vars hHA

theorem inv_mem_chartIntersectBase_of_isUnit {z : E} (hz : z ∈ chartIntersectBase C) (hu : IsUnit (⟨z, hz.1⟩ : C.R)) : z⁻¹ ∈ chartIntersectBase C := by
  exact ⟨((isUnitIn_iff_isUnit hz.1).2 hu).2.2, D.K.inv_mem hz.2⟩

theorem o1_le_scaledBoundaryNormalization (ep : Fin C.r ⊕ Fin D.numBoundary → E) : chartIntersectBase C ≤ scaledBoundaryNormalization C ep := by
  intro z hz
  refine ⟨?_, ?_⟩
  · show IsIntegral (chartIntersectBase C) z
    exact (isIntegral_algebraMap (R := chartIntersectBase C) (x := (⟨z, hz⟩ : chartIntersectBase C)))
  · exact mem_scaledBoundaryField_of_mem_K C ep hz.2

theorem chartBoundary_pow_mem_chartIntersectBase {A1 : Subalgebra k E} (hP1 : ChartPresentationFacts C A1) (b : Fin C.r ⊕ Fin D.numBoundary) :
    chartBoundary C b ^ C.chartRootOrder ∈ chartIntersectBase C := by
  have h := hP1.2.1.2.1 (finSumFinEquiv b)
  simpa [chartBoundaryFin] using h

theorem zs_mem_scaledBoundaryNormalization_of_secondGradingData {A1 : Subalgebra k E} (hP1 : ChartPresentationFacts C A1) (hA : C.MonomialCondition) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ} (h1 : SecondGradingData C ep M1 N1) (b : Fin C.r ⊕ Fin D.numBoundary) :
    scaledBoundary C ep b ∈ scaledBoundaryNormalization C ep := by
  have h2 : scaledBoundary C ep b ∈ scaledBoundaryField C ep := by
    show scaledBoundary C ep b ∈ IntermediateField.adjoin D.K (Set.range (scaledBoundary C ep))
    exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  refine ⟨?_, h2⟩
  show IsIntegral (chartIntersectBase C) (scaledBoundary C ep b)
  have hpow : scaledBoundary C ep b ^ C.chartRootOrder ∈ chartIntersectBase C := by
    rw [scaledBoundary, mul_pow]
    exact (chartIntersectBase C).mul_mem (h1.2.2.2.1 b).1 (chartBoundary_pow_mem_chartIntersectBase C hP1 b)
  exact IsIntegral.of_pow hA.2.1 (isIntegral_algebraMap (R := chartIntersectBase C) (x := (⟨_, hpow⟩ : chartIntersectBase C)))

theorem mem_subfieldClosure_of_mem_baseField {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) {S : Subalgebra k E} (hAS : ∀ a : D.A, (a : E) ∈ S) :
    ∀ x ∈ D.K, x ∈ Subfield.closure (S : Set E) := by
  intro x hx
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hD.K_eq_fractions x hx
  exact div_mem (Subfield.subset_closure (hAS ⟨a, ha⟩)) (Subfield.subset_closure (hAS ⟨b, hb⟩))

theorem mem_subfieldClosure_scaledBoundaryNormalization_of_mem_scaledBoundaryField {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) {A1 : Subalgebra k E} (hP1 : ChartPresentationFacts C A1)
    (hA : C.MonomialCondition) {ep : Fin C.r ⊕ Fin D.numBoundary → E} {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ}
    (h1 : SecondGradingData C ep M1 N1) : ∀ z ∈ scaledBoundaryField C ep, IsInFractionField (scaledBoundaryNormalization C ep) z := by
  let L : Subfield E := Subfield.closure (scaledBoundaryNormalization C ep : Set E)
  have hAO : ∀ a : D.A, (a : E) ∈ scaledBoundaryNormalization C ep := fun a =>
    o1_le_scaledBoundaryNormalization C ep (hP1.2.2.2.1 (hP1.2.2.1 a))
  have hK : ∀ x : D.K, algebraMap D.K E x ∈ L := fun x => mem_subfieldClosure_of_mem_baseField hD hAO x x.2
  let LI : IntermediateField D.K E := L.toIntermediateField hK
  have hle : IntermediateField.adjoin D.K (Set.range (scaledBoundary C ep)) ≤ LI := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    exact Subfield.subset_closure (zs_mem_scaledBoundaryNormalization_of_secondGradingData C hP1 hA h1 b)
  intro z hz
  exact mem_fractions_of_mem_closure (hle hz)

theorem scaledBoundaryNormalization_le_chartRing {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) (hc : C.IsChart) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    (hR : ∀ b, ep b ∈ C.R) : scaledBoundaryNormalization C ep ≤ C.R := by
  haveI := chartRing_isRegularLocalRing C hc.isHenselizationAtOrigin
  haveI : IsIntegrallyClosed C.R := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  intro z hz
  obtain ⟨a, ha, b, hb, -, rfl⟩ := mem_fractions_of_mem_scaledBoundaryField C hD hc hR z hz.2
  have hint : IsIntegral (chartIntersectBase C) (a / b) := hz.1
  exact div_mem_of_isIntegral_of_isIntegrallyClosed C.R ha hb (isIntegral_of_subalgebra_le inf_le_left hint)

end Basic

section Main

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} (C : RationalChart D)

theorem isLocalHom_scaledBoundaryNormalization_inclusion_chartRing {ep : Fin C.r ⊕ Fin D.numBoundary → E} (hle : scaledBoundaryNormalization C ep ≤ C.R) [IsLocalRing C.R]
    [IsLocalRing (scaledBoundaryNormalization C ep)] :
    IsLocalHom (Subalgebra.inclusion hle).toRingHom := by
  classical
  let O1T := chartIntersectBase C
  let Osh := scaledBoundaryNormalization C ep
  letI : Algebra O1T Osh := (Subalgebra.inclusion (o1_le_scaledBoundaryNormalization C ep)).toRingHom.toAlgebra
  have hint : Algebra.IsIntegral O1T Osh := by
    refine ⟨fun x => ?_⟩
    let f : Osh →ₐ[O1T] E := { (scaledBoundaryNormalization C ep).val.toRingHom with commutes' := fun _ => rfl }
    have hf : Function.Injective f := fun a b h => Subtype.ext h
    exact (isIntegral_algHom_iff f hf).1 x.2.1
  let φ : Osh →+* C.R := (Subalgebra.inclusion hle).toRingHom
  let P : Ideal Osh := (maximalIdeal C.R).comap φ
  haveI : P.IsPrime := Ideal.comap_isPrime φ (maximalIdeal C.R)
  have hPmem : ∀ z, z ∈ P ↔ φ z ∈ maximalIdeal C.R := fun _ => Iff.rfl
  have hPc : (P.comap (algebraMap O1T Osh)).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨?_, fun J x hle' hx hxJ => ?_⟩
    · intro h1
      rw [Ideal.mem_comap, hPmem, map_one, map_one] at h1
      exact (maximalIdeal.isMaximal C.R).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · have hxu : IsUnit (⟨(x : E), (x.2).1⟩ : C.R) := by
        by_contra hn
        exact hx (by
          rw [Ideal.mem_comap, hPmem, mem_maximalIdeal, mem_nonunits_iff]
          exact hn)
      have hxi := inv_mem_chartIntersectBase_of_isUnit C x.2 hxu
      have hx0 : (x : E) ≠ 0 := by
        intro h0
        apply hx
        have : x = 0 := Subtype.ext h0
        rw [this]; exact Ideal.zero_mem _
      have : (1 : O1T) = x * ⟨(x : E)⁻¹, hxi⟩ := Subtype.ext (by simp [mul_inv_cancel₀ hx0])
      rw [this]
      exact J.mul_mem_right _ hxJ
  have hPmax : P.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under P hPc
  have hPeq : P = maximalIdeal Osh := IsLocalRing.eq_maximalIdeal hPmax
  refine ⟨fun z hz => ?_⟩
  by_contra hn
  have hzm : z ∈ maximalIdeal Osh := (mem_maximalIdeal z).2 hn
  rw [← hPeq, hPmem] at hzm
  exact (mem_maximalIdeal _).1 hzm hz

theorem exists_essentiallyEtale_localization_adjoin_units {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) (hrat : C.IsOfRationalType) {ep : Fin C.r ⊕ Fin D.numBoundary → E}
    {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ} (h1 : SecondGradingData C ep M1 N1) (hR : ∀ b, ep b ∈ C.R) :
    ∃ Tk : Subalgebra k E, ∃ hO : scaledBoundaryNormalization C ep ≤ Tk,
      (letI := (Subalgebra.inclusion hO).toRingHom.toAlgebra; EssentiallyEtale (scaledBoundaryNormalization C ep) Tk) ∧ Tk ≤ C.R ∧
      IsIntegrallyClosed Tk ∧ (∀ x ∈ Tk, x⁻¹ ∈ C.R → x⁻¹ ∈ Tk) ∧ (∀ b, ep b ∈ Tk) ∧
      (∀ z : E, z ^ C.chartRootOrder = 1 → z ∈ Tk) := by
  obtain ⟨hc, hA, -, -, hS4⟩ := hrat
  have hle := scaledBoundaryNormalization_le_chartRing C hD hc hR
  haveI := chartRing_isRegularLocalRing C hc.isHenselizationAtOrigin
  obtain ⟨hreg, -⟩ := h1.2.2.2.2.2.2.2.1
  haveI : IsRegularLocalRing (scaledBoundaryNormalization C ep) := hreg
  haveI : IsIntegrallyClosed (scaledBoundaryNormalization C ep) := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  letI : Algebra (scaledBoundaryNormalization C ep) C.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  obtain ⟨ζ, hζκ, hζ⟩ := hS4.2
  have hζR : ζ ∈ C.R := hc.isHenselizationAtOrigin.1 ζ hζκ
  have hU := h1.2.2.2.1
  let g : Option (Fin C.r ⊕ Fin D.numBoundary) → C.R := fun o => o.elim ⟨ζ, hζR⟩ (fun b => ⟨ep b, hR b⟩)
  let a : Option (Fin C.r ⊕ Fin D.numBoundary) → scaledBoundaryNormalization C ep :=
    fun o => o.elim 1 (fun b => ⟨ep b ^ C.chartRootOrder, o1_le_scaledBoundaryNormalization C ep (hU b).1⟩)
  have ha : ∀ o, IsUnit (a o) := by
    rintro (_ | b)
    · exact isUnit_one
    · exact (isUnitIn_iff_isUnit _).1 (isUnitIn_mono (o1_le_scaledBoundaryNormalization C ep) (hU b))
  have hg : ∀ o, g o ^ C.chartRootOrder = algebraMap (scaledBoundaryNormalization C ep) C.R (a o) := by
    rintro (_ | b)
    · exact Subtype.ext (by simp [g, a, hζ.pow_eq_one])
    · rfl
  have hmA : IsUnit ((C.chartRootOrder : ℕ) : scaledBoundaryNormalization C ep) := by
    have : IsUnit ((C.chartRootOrder : k)) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hA.2.1.ne')
    simpa using this.map (algebraMap k (scaledBoundaryNormalization C ep))
  have hinj : Function.Injective (algebraMap (scaledBoundaryNormalization C ep) C.R) :=
    fun x y h => Subtype.ext (by have := congrArg (fun w : C.R => (w : E)) h; exact this)
  obtain ⟨T, hTe, hTinv, hgT⟩ := exists_essentiallyEtale_localization_adjoin_roots_of_units hinj C.chartRootOrder hA.2.1 hmA a ha g hg
  let Tk : Subalgebra k E :=
    { carrier := {x | ∃ h : x ∈ C.R, (⟨x, h⟩ : C.R) ∈ T}
      mul_mem' := fun {x y} hx hy => ⟨C.R.mul_mem hx.1 hy.1, T.mul_mem hx.2 hy.2⟩
      add_mem' := fun {x y} hx hy => ⟨C.R.add_mem hx.1 hy.1, T.add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c => ⟨C.R.algebraMap_mem c,
        T.algebraMap_mem (algebraMap k (scaledBoundaryNormalization C ep) c)⟩ }
  have hmemT : ∀ x : E, x ∈ Tk ↔ ∃ h : x ∈ C.R, (⟨x, h⟩ : C.R) ∈ T := fun _ => Iff.rfl
  have hO : scaledBoundaryNormalization C ep ≤ Tk := fun z hz => ⟨hle hz, T.algebraMap_mem (⟨z, hz⟩ : scaledBoundaryNormalization C ep)⟩
  letI : Algebra (scaledBoundaryNormalization C ep) Tk := (Subalgebra.inclusion hO).toRingHom.toAlgebra
  let e : T ≃ₐ[scaledBoundaryNormalization C ep] Tk :=
    { toFun := fun t => ⟨((t : C.R) : E), ⟨(t : C.R).2, t.2⟩⟩
      invFun := fun x => ⟨⟨x, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  haveI : IsIntegrallyClosed T := essentiallyEtaleOverNormalIsNormal (scaledBoundaryNormalization C ep) T hTe
  refine ⟨Tk, hO, essentiallyEtale_of_algEquiv hTe e, fun x hx => hx.1, IsIntegrallyClosed.of_equiv e.toRingEquiv,
    fun x hx hxi => ?_, fun b => ⟨hR b, hgT (some b)⟩, fun z hz => ?_⟩
  · by_cases h0 : x = 0
    · rw [h0, inv_zero]; exact Tk.zero_mem
    have hu : IsUnit (⟨x, hx.1⟩ : C.R) := (isUnitIn_iff_isUnit hx.1).1 ⟨hx.1, h0, hxi⟩
    obtain ⟨d, hdT, hxd⟩ := hTinv _ hx.2 hu
    have hd : ((d : C.R) : E) = x⁻¹ := by
      have := congrArg (fun w : C.R => (w : E)) hxd
      simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at this
      field_simp
      rw [mul_comm]; exact this
    rw [← hd]
    exact ⟨(d : C.R).2, hdT⟩
  · haveI : NeZero C.chartRootOrder := ⟨hA.2.1.ne'⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    exact Tk.pow_mem ⟨hζR, hgT none⟩ i

theorem mem_fractionField_essEtaleLocalization_of_mem_adjoinRoots {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) {A1 : Subalgebra k E} (hP1 : ChartPresentationFacts C A1) (hA : C.MonomialCondition)
    {ep : Fin C.r ⊕ Fin D.numBoundary → E} {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ} (h1 : SecondGradingData C ep M1 N1)
    (hRep : ∀ b, ep b ∈ C.R) {Tk : Subalgebra k E} (hOT : scaledBoundaryNormalization C ep ≤ Tk) (hep : ∀ b, ep b ∈ Tk)
    (hmu : ∀ z : E, z ^ C.chartRootOrder = 1 → z ∈ Tk) : ∀ x ∈ kummerExtension D.K (chartBoundaryFin C) C.chartRootOrder, IsInFractionField Tk x := by
  let L : Subfield E := Subfield.closure (Tk : Set E)
  have hAT : ∀ a : D.A, (a : E) ∈ Tk := fun a => hOT (o1_le_scaledBoundaryNormalization C ep (hP1.2.2.2.1 (hP1.2.2.1 a)))
  have hK : ∀ x : D.K, algebraMap D.K E x ∈ L := fun x => mem_subfieldClosure_of_mem_baseField hD hAT x x.2
  let LI : IntermediateField D.K E := L.toIntermediateField hK
  have hle : IntermediateField.adjoin D.K (Set.range (chartBoundaryFin C) ∪ {z : E | z ^ C.chartRootOrder = 1}) ≤ LI := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | hz)
    · have hep0 : ep (finSumFinEquiv.symm i) ≠ 0 := (isUnitIn_ep C hA h1 hRep _).2.1
      have : chartBoundaryFin C i = scaledBoundary C ep (finSumFinEquiv.symm i) / ep (finSumFinEquiv.symm i) := by
        rw [scaledBoundary, chartBoundaryFin]; field_simp
      rw [this]
      exact div_mem (Subfield.subset_closure (hOT (zs_mem_scaledBoundaryNormalization_of_secondGradingData C hP1 hA h1 _)))
        (Subfield.subset_closure (hep _))
    · exact Subfield.subset_closure (hmu _ hz)
  intro x hx
  exact mem_fractions_of_mem_closure (hle hx)

theorem inter_adjoinRoots_le_essEtaleLocalization (hSL : InterAdjoinRootsIsLocal C) {n ρ : ℕ} (hD : D.IsValidWithoutGoodOrDensity n ρ) {A1 : Subalgebra k E} (hP1 : ChartPresentationFacts C A1)
    (hA : C.MonomialCondition) {ep : Fin C.r ⊕ Fin D.numBoundary → E} {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ}
    (h1 : SecondGradingData C ep M1 N1) (hRep : ∀ b, ep b ∈ C.R) {Tk : Subalgebra k E} [IsIntegrallyClosed Tk]
    (hOT : scaledBoundaryNormalization C ep ≤ Tk) (hinv : ∀ x ∈ Tk, x⁻¹ ∈ C.R → x⁻¹ ∈ Tk) (hep : ∀ b, ep b ∈ Tk)
    (hmu : ∀ z : E, z ^ C.chartRootOrder = 1 → z ∈ Tk) : C.R ⊓ adjoinRootsSubalgebra C ≤ Tk := by
  obtain ⟨M, -, heq⟩ := hSL
  have hfr := mem_fractionField_essEtaleLocalization_of_mem_adjoinRoots C hD hP1 hA h1 hRep hOT hep hmu
  have hO1T : chartIntersectBase C ≤ Tk := fun z hz => hOT (o1_le_scaledBoundaryNormalization C ep hz)
  have hN : ∀ x : Statement.RationalCharts.kummerNormalization D.K (chartIntersectBase C) (chartBoundaryFin C) C.chartRootOrder, (x : E) ∈ Tk := by
    intro x
    obtain ⟨a, ha, b, hb, -, hx⟩ := hfr x x.2.2
    have hint : IsIntegral (chartIntersectBase C) (x : E) := x.2.1
    rw [hx] at hint ⊢
    exact div_mem_of_isIntegral_of_isIntegrallyClosed Tk ha hb (isIntegral_of_subalgebra_le hO1T hint)
  rw [heq]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨a, b, hb, rfl⟩
  have h1b : (1 : E) / b ∈ localizationAt (Statement.RationalCharts.kummerNormalization D.K (chartIntersectBase C) (chartBoundaryFin C) C.chartRootOrder) M :=
    Algebra.subset_adjoin ⟨1, b, hb, by simp⟩
  rw [← heq] at h1b
  have hbi : (b : E)⁻¹ ∈ Tk := hinv _ (hN b) (by simpa using h1b.1)
  rw [div_eq_mul_inv]
  exact Tk.mul_mem (hN a) hbi

theorem secondGradingInChart_of_interAdjoinRootsIsLocal {n ρ : ℕ} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ} {p0 : Fin C.c}
    {A1 : Subalgebra k E} (hSH : SlicingHypotheses n ρ D C X al cg p0) (hP1 : ChartPresentationFacts C A1) (hSL : InterAdjoinRootsIsLocal C)
    {ep : Fin C.r ⊕ Fin D.numBoundary → E} {M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)} {N1 : ℕ}
    (h1 : SecondGradingData C ep M1 N1) (hR : ∀ b, ep b ∈ C.R) : SecondGradingInChart C ep := by
  have hD := hSH.satisfiesConditionsWithoutDensity.toIsValidWithoutGoodOrDensity
  obtain ⟨hc, hA, -, -, -⟩ := hSH.isOfRationalType
  have hle := scaledBoundaryNormalization_le_chartRing C hD hc hR
  haveI := chartRing_isRegularLocalRing C hc.isHenselizationAtOrigin
  obtain ⟨hreg, -⟩ := h1.2.2.2.2.2.2.2.1
  haveI : IsRegularLocalRing (scaledBoundaryNormalization C ep) := hreg
  obtain ⟨Tk, hO, hTe, hTR, hTic, hinv, hep, hmu⟩ := exists_essentiallyEtale_localization_adjoin_units C hD hSH.isOfRationalType h1 hR
  haveI := hTic
  have hSnT := inter_adjoinRoots_le_essEtaleLocalization C hSL hD hP1 hA h1 hR hO hinv hep hmu
  have hTRie : IsLocalIndEtaleOver Tk C.R := indEtale_cancellation_isLocalIndEtaleOver hSnT hTR hP1.1 (by
    letI := (Subalgebra.inclusion hTR).toRingHom.toAlgebra
    refine ⟨fun x hx => ?_⟩
    have hxR : (x : E) ∈ C.R := hTR x.2
    have hu : IsUnitIn C.R (x : E) := (isUnitIn_iff_isUnit hxR).2 hx
    exact (isUnitIn_iff_isUnit x.2).1 ⟨x.2, hu.2.1, hinv _ x.2 hu.2.2⟩)
  obtain ⟨hTR', hLT⟩ := hTRie
  letI iOR : Algebra (scaledBoundaryNormalization C ep) C.R := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI iOT : Algebra (scaledBoundaryNormalization C ep) Tk := (Subalgebra.inclusion hO).toRingHom.toAlgebra
  letI iTR : Algebra Tk C.R := (Subalgebra.inclusion hTR').toRingHom.toAlgebra
  haveI : IsScalarTower (scaledBoundaryNormalization C ep) Tk C.R := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hloc : IsLocalHom (algebraMap (scaledBoundaryNormalization C ep) C.R) := isLocalHom_scaledBoundaryNormalization_inclusion_chartRing C hle
  have hLO : LocalIndEtale (scaledBoundaryNormalization C ep) C.R := localIndEtale_essentiallyEtale_trans_of_isLocalHom_total hTe hLT hloc
  refine ⟨hR, mem_fractions_of_mem_scaledBoundaryField C hD hc hR, ⟨hle, hLO⟩, fun z => ⟨?_, fun hz => ⟨hle hz, hz.2⟩⟩, fun z => ?_⟩
  · rintro ⟨hzR, hzK⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := mem_subfieldClosure_scaledBoundaryNormalization_of_mem_scaledBoundaryField C hD hP1 hA h1 _ hzK
    haveI := faithfullyFlat_of_localIndEtale hLO
    obtain ⟨y, hy⟩ := dvd_of_dvd_algebraMap_of_faithfullyFlat (A := scaledBoundaryNormalization C ep) (B := C.R) ⟨a, ha⟩ ⟨b, hb⟩ ⟨a / b, hzR⟩
      (Subtype.ext (by
        show (b : E) * (a / b) = a
        field_simp))
    have hy' : (b : E) * (y : E) = a := congrArg Subtype.val hy
    have : a / b = (y : E) := by rw [← hy']; field_simp
    rw [this]; exact y.2
  · have hm := map_maximalIdeal_of_localIndEtale hLO
    have hset : {w : C.R | IsInMaximalIdeal (scaledBoundaryNormalization C ep) w} = (algebraMap (scaledBoundaryNormalization C ep) C.R) '' (maximalIdeal (scaledBoundaryNormalization C ep)) := by
      ext w
      constructor
      · rintro ⟨hwO, hnu⟩
        exact ⟨⟨w, hwO⟩, (mem_maximalIdeal _).2 (fun hu => hnu ((isUnitIn_iff_isUnit hwO).2 hu)), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, fun hu => (mem_maximalIdeal x).1 hx ((isUnitIn_iff_isUnit x.2).1 hu)⟩
    have hspan : Ideal.span ((algebraMap (scaledBoundaryNormalization C ep) C.R) '' (maximalIdeal (scaledBoundaryNormalization C ep))) =
        (maximalIdeal (scaledBoundaryNormalization C ep)).map (algebraMap (scaledBoundaryNormalization C ep) C.R) := rfl
    rw [hset, hspan, hm]
    exact ⟨fun h => (mem_maximalIdeal z).2 (fun hu => h.2 ((isUnitIn_iff_isUnit z.2).2 hu)),
      fun h => ⟨z.2, fun hu => (mem_maximalIdeal z).1 h ((isUnitIn_iff_isUnit z.2).1 hu)⟩⟩

end Main

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ChartIndEtaleLocalOverBaseOfInterLocal : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D) (X : Derivation k E E)
    (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
    SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 → InterAdjoinRootsIsLocal C →
  ∀ (M1 : AddSubgroup (Fin C.r ⊕ Fin D.numBoundary → ℤ)) (N1 : ℕ) (ep : Fin C.r ⊕ Fin D.numBoundary → E), SecondGradingData C ep M1 N1 →
    (∀ b, ep b ∈ C.R) → SecondGradingInChart C ep ∧ SecondGradingComparison C ep

theorem chartIndEtaleLocalOverBaseOfInterLocal : ChartIndEtaleLocalOverBaseOfInterLocal k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hSH hP1 hSL M1 N1 ep h1 hR
  exact ⟨secondGradingInChart_of_interAdjoinRootsIsLocal C hSH hP1 hSL h1 hR,
    secondGradingComparison_of_secondGradingData C hSH.isOfRationalType.2.1 (fun i => boundary_ne_zero_of_satisfiesConditionsWithoutDensity (k := k) (Ω := Ω) hSH.satisfiesConditionsWithoutDensity i) h1 hR⟩

theorem chartIndEtaleLocalOverBase_of_forall_interAdjoinRootsIsLocal
    (hSL : ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D)
      (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) (A1 : Subalgebra k E),
      SlicingHypotheses n ρ D C X al cg p0 → ChartPresentationFacts C A1 → InterAdjoinRootsIsLocal C) : ChartLocalIndEtaleOverScaledNormalization k Ω := by
  intro n ρ E _ _ D C X al cg p0 A1 hSH hP1 M1 N1 ep h1 hR
  exact chartIndEtaleLocalOverBaseOfInterLocal k Ω n ρ E D C X al cg p0 A1 hSH hP1 (hSL n ρ E D C X al cg p0 A1 hSH hP1) M1 N1 ep h1 hR

end Foliation.AllRanks.Local.Slicing
