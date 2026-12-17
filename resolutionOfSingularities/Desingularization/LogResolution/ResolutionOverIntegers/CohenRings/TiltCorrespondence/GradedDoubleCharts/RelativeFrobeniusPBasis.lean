import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PBasisLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedChartMapOfPBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TiltDoubleChartFamily
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedLocalizationOfDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.FrobeniusFinite
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
universe u

variable {p : ℕ} [hp : Fact p.Prime]

theorem isPBasisOfRing_cast {A : Type u} [CommRing A] {n n' : ℕ} (hn : n = n') {t : Fin n → A} (ht : IsPBasisOfRing p t) :
    IsPBasisOfRing p (fun i => t (Fin.cast hn.symm i)) := by
  subst hn
  exact ht

theorem isUnitIn_pow_mul {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a)
    (hb : IsUnitIn R b) (n : ℕ) : IsUnitIn R (a ^ n * b) := by
  refine ⟨mul_mem (pow_mem ha.1 n) hb.1, mul_ne_zero (pow_ne_zero n ha.2.1) hb.2.1, ?_⟩
  rw [mul_inv, ← inv_pow]
  exact mul_mem (pow_mem ha.2.2 n) hb.2.2

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [Field Kb] [Algebra κ Kb]
  (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (xb : Fin D.n → D.Rb) (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))
include hxb

theorem tiltToChartQuotient_relFrobenius (c : (Fin D.n → Fin p) → D.Rb) : D.ιb (relFrobenius p xb c) =
    relFrobenius p (fun i => Ideal.Quotient.mk (Ideal.span {(p : D.S)}) (D.C.coord i)) fun I => D.ιb (c I) := by
  rw [← FrobeniusIdealRefinement.relFrobenius_map]
  simp only [hxb]

theorem exists_eq_relFrobenius_add_tiltUniformizer_pow_mul (a : D.Rb) : ∃ c z, a = relFrobenius p xb c + D.πRb ^ p * z := by
  have h0 : ((p : ℕ) : D.S ⧸ Ideal.span {(p : D.S)}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc, -⟩ := D.C.fpair.2.2 (D.ιb a)
  have h1 : ∀ z : D.S ⧸ Ideal.span {(p : D.S)}, ∃ (g : D.Rb) (y : D.S ⧸ Ideal.span {(p : D.S)}),
      z = D.ιb g + y * Ideal.Quotient.mk _ D.C.monomial := fun z => by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, y, e⟩ := (D.modπb 1).1 s
    refine ⟨g, Ideal.Quotient.mk _ y, ?_⟩
    rw [sub_eq_iff_eq_add'] at e
    rw [e, pow_one, map_mul, mul_comm]
  choose g y hgy using h1
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    (relFrobenius p (fun i => Ideal.Quotient.mk (Ideal.span {(p : D.S)}) (D.C.coord i)) fun I => y (c I))
  have e : D.ιb a = relFrobenius p (fun i => Ideal.Quotient.mk (Ideal.span {(p : D.S)}) (D.C.coord i))
      fun I => D.ιb (g (c I)) + y (c I) * Ideal.Quotient.mk _ D.C.monomial := by
    rw [show (fun I => D.ιb (g (c I)) + y (c I) * Ideal.Quotient.mk _ D.C.monomial) = c from
      funext fun I => (hgy _).symm]
    exact hc
  obtain ⟨z, hz⟩ := (D.modπb p).2 (a - relFrobenius p xb fun I => g (c I)) ⟨w, by
    rw [map_sub, tiltToChartQuotient_relFrobenius D xb hxb, e, FrobeniusIdealRefinement.relFrobenius_add hp.out h0, FrobeniusIdealRefinement.relFrobenius_mul_const, map_mul, map_pow, hw]
    ring⟩
  exact ⟨_, z, by rw [← hz]; ring⟩

theorem eq_zero_of_relFrobenius_eq_zero [IsNoetherianRing D.Rb] (hπ : Ideal.span {D.πRb} ≠ ⊤) (c : (Fin D.n → Fin p) → D.Rb)
    (hc : relFrobenius p xb c = 0) : c = 0 := by
  have h1 : (fun I => D.ιb (c I)) = 0 := FrobeniusIdealRefinement.eq_of_relFrobenius_eq D.C.fpair.2.2 (by
    have := tiltToChartQuotient_relFrobenius D xb hxb c
    rw [hc, map_zero] at this
    refine this.symm.trans ?_
    simp [relFrobenius, hp.out.ne_zero])
  funext I
  have h2 : c I ∈ ⨅ i : ℕ, Ideal.span {D.πRb} ^ i := Ideal.mem_iInf.2 fun M => by
    obtain ⟨z, hz⟩ := (D.modπb M).2 (c I) ⟨0, by rw [congrFun h1 I, mul_zero, map_zero]; rfl⟩
    rw [Ideal.span_singleton_pow, hz]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain _ hπ] at h2
end

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field κ] [CharP κ p] [Field Kb] [Algebra κ Kb] {j : ℕ}

theorem exists_one_add_uniformizer_mul_relFrobenius_basis (hF : (frobenius κ p).Finite) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (Gb : TorusGrading κ Kb j) (hfg : D.Rb.FG)
    (hib : Gb.IsHomogeneous D.Rb) (xb : Fin D.n → D.Rb) (hxb : ∀ l, D.ιb (xb l) = Ideal.Quotient.mk _ (D.C.coord l))
    (hw : ∀ l, ∃ w, ((xb l : D.Rb) : Kb) ∈ Gb.pc w) {dπ : Fin j → ℤ} (hπ : ((D.πRb : D.Rb) : Kb) ∈ Gb.pc dπ)
    (hnb : Ideal.span {D.πRb} ≠ ⊤) :
    ∃ e₀ : D.Rb, ((1 + D.πRb * e₀ : D.Rb) : Kb) ∈ Gb.pc 0 ∧
      (∀ a : D.Rb, ∃ c, (1 + D.πRb * e₀) ^ p * a = relFrobenius p xb c) ∧ ∀ c, relFrobenius p xb c = 0 → c = 0 := by
  have : CharP D.Rb p := charP_of_injective_algebraMap (algebraMap κ D.Rb).injective p
  have : Algebra.FiniteType κ D.Rb := (Subalgebra.fg_iff_finiteType _).1 hfg
  have : IsNoetherianRing D.Rb := Algebra.FiniteType.isNoetherianRing κ _
  obtain ⟨e', he'⟩ := exists_one_add_mul_pow_mul_eq_relFrobenius (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.RegularLocusOpen.frobenius_finite_of_essFiniteType κ D.Rb hF) xb D.πRb (exists_eq_relFrobenius_add_tiltUniformizer_pow_mul D xb hxb)
  obtain ⟨e₀, hf0, hf⟩ := exists_one_add_mul_mem_piece_zero hib xb hw D.πRb hπ e' he'
  exact ⟨e₀, hf0, hf, eq_zero_of_relFrobenius_eq_zero D xb hxb hnb⟩

theorem isPBasisOfRing_inclusion_of_eq_adjoinInverse {B B' : Subalgebra κ Kb} (hle : B ≤ B') (b f : B) (hb0 : (b : Kb) ≠ 0) (hB' : B' = adjoinInverse B (b : Kb))
    (hfb : f ∣ b) {d : ℕ} (t : Fin d → B) (hs : ∀ a : B, ∃ c, f ^ p * a = relFrobenius p t c)
    (hi : ∀ c, relFrobenius p t c = 0 → c = 0) : IsPBasisOfRing p (fun i => Subalgebra.inclusion hle (t i)) := by
  have : CharP B' p := charP_of_injective_algebraMap (algebraMap κ B').injective p
  letI : Algebra B B' := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have inv : (b : Kb)⁻¹ ∈ B' := hB'.ge (TiltIntegrality.inv_mem_adjoinInverse _ _)
  have hu : IsUnit (algebraMap B B' b) := IsUnit.of_mul_eq_one ⟨_, inv⟩ (Subtype.ext (mul_inv_cancel₀ hb0))
  have : IsLocalization.Away b B' := IsLocalization.Away.mk _ hu
    (fun y => by
      obtain ⟨n, hn'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff b.2 hb0).1 (hB'.le y.2)
      exact ⟨n, ⟨_, hn'⟩, Subtype.ext (mul_comm _ _)⟩)
    (fun a c hac => ⟨0, by rw [Subalgebra.inclusion_injective hle hac]⟩)
  exact isPBasisOfRing_algebraMap_of_isLocalizationAway (R' := B') b f (Subalgebra.inclusion_injective hle) (isUnit_of_dvd_unit (map_dvd _ hfb) hu) t hs hi

omit [CharP κ p] in
theorem exists_eq_pow_mul_one_add_uniformizer_mul (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) (a g gi : D.R) (b hb e₀ : D.Rb) (k : ℕ) (hgi : g * gi = 1)
    (e1 : D.e1 a = Ideal.Quotient.mk _ b) (e2 : D.e1 g = Ideal.Quotient.mk _ hb) (hbk : b = hb ^ k * (1 + D.πRb * e₀)) :
    ∃ z : D.R, a = g ^ k * (1 + D.πR * z) := by
  obtain ⟨z, hz⟩ : ∃ z : D.R, z * D.πR = a - g ^ k := by
    refine Ideal.mem_span_singleton'.1 ?_
    rw [← D.e1_ker, RingHom.mem_ker, map_sub, map_pow, e1, e2, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton'.2 ⟨hb ^ k * e₀, by rw [hbk]; ring⟩
  have : g ^ k * gi ^ k = 1 := by rw [← mul_pow, hgi, one_pow]
  exact ⟨z * gi ^ k, by linear_combination -hz - D.πR * z * this⟩

omit [CharP κ p] in
theorem span_tiltUniformizer_ne_top (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb) {R : Subalgebra Λ K} (hR : R ∈ spec D.R)
    (h1 : (1 : K) ∉ spanIn R {((D.πR : D.R) : K)}) : Ideal.span {D.πRb} ≠ ⊤ := fun h => by
  have h2 : (1 : D.R) ∈ RingHom.ker D.e1 := by
    rw [RingHom.mem_ker, map_one, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, h]
    trivial
  rw [D.e1_ker] at h2
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 h2
  exact h1 (Submodule.mem_span_singleton.2 ⟨⟨c, le_of_mem_spec hR c.2⟩, congrArg Subtype.val hc'⟩)
end

theorem existsGradedLocalizationOfDoubleChart (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : ExistsGradedLocalizationOfDoubleChart Λ hB := by
  intro K₃ _ _ _ Kb _ _ _ jj r F₃ Fb AA AAb α X Xb eκ hIn g hb l hgl hbl hg0 hb0 heq D hD ⟨R₀, hR₀, h1₀⟩
  obtain ⟨hA, hX, -, -, hI, -, -, hπ, -, hAb, hXb, -, hIb, -, hπb, hXw, -, -, -, hκ⟩ := hIn
  obtain ⟨hT, hR, hRb, hi, hib, 𝒢, hι, xb, hxb, hw⟩ := hD
  have hc := isNormalAffineChart_adjoinInverse_and_spec_eq F₃.G hA g hg0
  have hcb := isNormalAffineChart_adjoinInverse_and_spec_eq Fb.G hAb hb hb0
  rw [← hR] at hc hR₀
  rw [← hRb] at hcb
  have hπR := hT.2.2.1
  have hπRb := hT.2.2.2.1
  have he1 := hT.2.2.2.2.1
  have bd : ∀ R ∈ spec D.R, (1 : K₃) ∉ pullback F₃.X F₃.π R → (1 : K₃) ∉ spanIn R {((D.πR : D.R) : K₃)} :=
    fun R hR' h => by
      rw [hπR, ← hπ R (hX.ge (hc.2.le hR').1)]
      exact h
  have bdb : ∀ R ∈ spec D.Rb, (1 : Kb) ∉ pullback Fb.X Fb.π R → (1 : Kb) ∉ spanIn R {((D.πRb : D.Rb) : Kb)} :=
    fun R hR' h => by
      rw [hπRb, ← hπb R (hXb.ge (hcb.2.le hR').1)]
      exact h
  have hnb := span_tiltUniformizer_ne_top D hR₀ (bd R₀ hR₀ h1₀)
  obtain ⟨dπ, hdπ⟩ := exists_prod_mem_piece Fb.G Finset.univ (fun i => ((Xb i : AAb) : Kb) ^ α i)
    fun i => ⟨_, pow_mem_piece_nsmul Fb.G (hXw i) _⟩
  rw [← hπRb] at hdπ
  obtain ⟨e₀, hf0, hf, hind⟩ := exists_one_add_uniformizer_mul_relFrobenius_basis (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.FrobeniusFiniteIntegralClosure.isFrobeniusFinite_of_isPBasis p hB.pbasis) D Fb.G hcb.1.1 hib
    xb hxb (fun i => ⟨_, hw i⟩) hdπ hnb
  obtain ⟨k, hk⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_adjoinInv_iff hb.2 hb0).1 (hRb.le (1 + D.πRb * e₀).2)
  obtain ⟨b', hb'⟩ : ∃ b' : AAb, (b' : Kb) = (hb : Kb) ^ k * ((1 + D.πRb * e₀ : D.Rb) : Kb) :=
    ⟨⟨_, hk⟩, rfl⟩
  have hb'w : (b' : Kb) ∈ Fb.G.pc (k • l) := by
    have := Fb.G.mul _ _ _ _ (pow_mem_piece_nsmul Fb.G hbl k) hf0
    rwa [add_zero, ← hb'] at this
  obtain ⟨a', ha'w, ha'⟩ := hκ _ b' hb'w
  obtain ⟨ga, hga⟩ : ∃ x : D.R, (x : K₃) = a' := ⟨⟨_, hR.ge (TiltIntegrality.mem_adjoinInverse_of_mem _ _ a'.2)⟩, rfl⟩
  obtain ⟨gg, hgg⟩ : ∃ x : D.R, (x : K₃) = g := ⟨⟨_, hR.ge (TiltIntegrality.mem_adjoinInverse_of_mem _ _ g.2)⟩, rfl⟩
  obtain ⟨gi, hgi⟩ : ∃ x : D.R, (x : K₃) = (g : K₃)⁻¹ := ⟨⟨_, hR.ge (TiltIntegrality.inv_mem_adjoinInverse _ _)⟩, rfl⟩
  obtain ⟨gb, hgb⟩ : ∃ x : D.Rb, (x : Kb) = b' := ⟨⟨_, hRb.ge (TiltIntegrality.mem_adjoinInverse_of_mem _ _ b'.2)⟩, rfl⟩
  obtain ⟨gh, hgh⟩ : ∃ x : D.Rb, (x : Kb) = hb := ⟨⟨_, hRb.ge (TiltIntegrality.mem_adjoinInverse_of_mem _ _ hb.2)⟩, rfl⟩
  have e1a := he1 a' b' ga gb ha' hga hgb
  have hbk : gb = gh ^ k * (1 + D.πRb * e₀) := Subtype.ext (by rw [hgb, hb', ← hgh]; rfl)
  obtain ⟨z, hz⟩ := exists_eq_pow_mul_one_add_uniformizer_mul D ga gg gi gb gh e₀ k (Subtype.ext (by
    show (gg : K₃) * gi = 1
    rw [hgg, hgi, mul_inv_cancel₀ hg0])) e1a (he1 g hb gg gh heq hgg hgh) hbk
  have ua : ∀ R ∈ spec D.R, (1 : K₃) ∉ pullback F₃.X F₃.π R → IsUnitIn R (ga : K₃) := fun R hR' h => by
    have e3 : (ga : K₃) = (g : K₃) ^ k * ((1 + D.πR * z : D.R) : K₃) := by rw [hz, ← hgg]; rfl
    rw [e3]
    exact isUnitIn_pow_mul (hc.2.le hR').2 (isUnitIn_one_add_mul hR' D.πR z (bd R hR' h)) k
  have ub : ∀ R ∈ spec D.Rb, (1 : Kb) ∉ pullback Fb.X Fb.π R → IsUnitIn R (gb : Kb) := fun R hR' h => by
    rw [hgb, hb']
    exact isUnitIn_pow_mul (hcb.2.le hR').2 (isUnitIn_one_add_mul hR' D.πRb e₀ (bdb R hR' h)) k
  have ha0 : (ga : K₃) ≠ 0 := (ua R₀ hR₀ h1₀).2.1
  have hfne : ((1 + D.πRb * e₀ : D.Rb) : Kb) ≠ 0 := fun h => hnb ((Ideal.eq_top_iff_one _).2
    (Ideal.mem_span_singleton'.2 ⟨-e₀, by
      have : 1 + D.πRb * e₀ = 0 := Subtype.ext h
      linear_combination -this⟩))
  have hb'0 : (b' : Kb) ≠ 0 := by
    rw [hb']
    exact mul_ne_zero (pow_ne_zero _ hb0) hfne
  have ha'0 : (a' : K₃) ≠ 0 := hga ▸ ha0
  have hgb0 : (gb : Kb) ≠ 0 := by
    rw [hgb]
    exact hb'0
  have hgaw : (ga : K₃) ∈ F₃.G.pc (k • l) := by
    rw [hga]
    exact ha'w
  obtain ⟨h, hh, hhl⟩ := hι.1 _ ga hgaw
  obtain ⟨D', θ, L⟩ := exists_isDoubleChartLocalization D ga gb ha0 hgb0 e1a h hhl
  have hT' := L.isDoubleChartOfTilt AA AAb α X Xb eκ hT a' b' hga hgb ha'0 hb'0 ha'
  obtain ⟨hn, -, hco⟩ := L.co
  obtain ⟨𝒢', hwt, hι'⟩ := L.exists_isGradedChartMap F₃.G 𝒢 hι hh hgaw ha0 hn (fun i => (hco i).1) L.monomial_eq
  have hR' : D'.R = adjoinInverse AA ((g * a' : AA) : K₃) := by
    rw [L.hR, hga, hR]
    exact adjoinInverse_adjoinInverse AA g.2 a'.2 hg0 ha'0
  have hRb' : D'.Rb = adjoinInverse AAb ((hb * b' : AAb) : Kb) := by
    rw [L.hRb, hgb, hRb]
    exact adjoinInverse_adjoinInverse AAb hb.2 b'.2 hb0 hb'0
  have w1 : ((g * a' : AA) : K₃) ∈ F₃.G.pc (l + k • l) := F₃.G.mul _ _ _ _ hgl ha'w
  have w2 : ((hb * b' : AAb) : Kb) ∈ Fb.G.pc (l + k • l) := Fb.G.mul _ _ _ _ hbl hb'w
  have n1 : ((g * a' : AA) : K₃) ≠ 0 := mul_ne_zero hg0 ha'0
  have n2 : ((hb * b' : AAb) : Kb) ≠ 0 := mul_ne_zero hb0 hb'0
  have q : eκ (Ideal.Quotient.mk _ (g * a')) = Ideal.Quotient.mk _ (hb * b') := by
    rw [map_mul, map_mul, heq, ha', map_mul]
  have hxb' : ∀ i, D'.ιb (Subalgebra.inclusion L.tiltAffineRing_le (xb (Fin.cast hn.symm i))) =
      Ideal.Quotient.mk _ (D'.C.coord i) := fun i =>
    (L.ιb _ _ _ rfl (hxb _).symm).trans (congrArg _ (hco (Fin.cast hn.symm i)).1.symm)
  have hw' : ∀ i, ((Subalgebra.inclusion L.tiltAffineRing_le (xb (Fin.cast hn.symm i)) : D'.Rb) : Kb) ∈
      Fb.G.pc (𝒢'.wt i) := fun i => by
    rw [hwt]
    exact hw _
  have i1 : F₃.G.IsHomogeneous D'.R := by
    rw [hR']
    exact (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.localizationAwayIsChart Λ K₃ _ F₃.G AA _ hA (g * a').2 n1).2.2 hI ⟨_, w1⟩
  have i2 : Fb.G.IsHomogeneous D'.Rb := by
    rw [hRb']
    exact (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.localizationAwayIsChart κ Kb _ Fb.G AAb _ hAb (hb * b').2 n2).2.2 hIb ⟨_, w2⟩
  have pb := isPBasisOfRing_cast hn (isPBasisOfRing_inclusion_of_eq_adjoinInverse L.tiltAffineRing_le gb (1 + D.πRb * e₀) hgb0 L.hRb ⟨gh ^ k, by rw [hbk, mul_comm]⟩ xb hf hind)
  have s1 := (isNormalAffineChart_adjoinInverse_and_spec_eq F₃.G hc.1 ga ha0).2
  have s2 := (isNormalAffineChart_adjoinInverse_and_spec_eq Fb.G hcb.1 gb hgb0).2
  rw [← L.hR] at s1
  rw [← L.hRb] at s2
  refine ⟨D', ⟨θ, h, ga, gb, ha0, L⟩, ⟨⟨g * a', hb * b', _, w1, w2, n1, n2, hR', hRb', q⟩, hT',
    isGradedDoubleChart_of_isDoubleChartOfTilt AA AAb α X Xb eκ F₃.G Fb.G hT' _ _ w1 w2 n1 n2 hR' hRb' q hκ (fun i => ⟨_, hXw i⟩) i1 i2 𝒢' hι'
      _ hxb' hw', _, hxb', fun i => ⟨_, hw' i⟩, pb⟩, ?_, ?_, ?_, ?_⟩
  · rw [s1, ← hR]
    exact fun _ h => h.1
  · rw [s2, ← hRb]
    exact fun _ h => h.1
  · rw [s1, ← hR]
    exact fun R h h1 => ⟨h, ua R h h1⟩
  · rw [s2, ← hRb]
    exact fun R h h1 => ⟨h, ub R h h1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
