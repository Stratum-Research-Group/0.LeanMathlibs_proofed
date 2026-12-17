import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousAdjoinInverse
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnit_coe_iff {R : Subalgebra k K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isUnit_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localization (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem mem_localization_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localization A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnit_localization_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localization _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem not_isUnit_localization_of_mem {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) {y : A} (hy : y ∈ q) :
    ¬ IsUnitIn (localizationAt A q) (y : K) := by
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, c, hc, he⟩ := (mem_localization_iff hq).1 hinv
  have hc0 := coe_ne_zero_of_not_mem hc
  have h1 : (y : K)⁻¹ * c = a := (eq_div_iff hc0).1 he
  have e : (c : K) = a * y := by
    calc (c : K) = (y : K) * ((y : K)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = a * y := by rw [h1, mul_comm]
  have : c = a * y := Subtype.ext (by rw [e]; rfl)
  exact hc (this ▸ q.mul_mem_left a hy)

theorem isUnit_localization_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (a : A) :
    IsUnitIn (localizationAt A q) (a : K) ↔ a ∉ q :=
  ⟨fun h ha => not_isUnit_localization_of_mem hq ha h, fun h => isUnit_localization_of_not_mem h⟩

theorem isUnit_div_localization_iff {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) (a b : A) (hb : b ∉ q) :
    IsUnitIn (localizationAt A q) ((a : K) / b) ↔ a ∉ q := by
  constructor
  · intro h ha
    apply not_isUnit_localization_of_mem hq ha
    have e : (a : K) = (a : K) / b * b := by rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    rw [e]; exact isUnit_mul h (isUnit_localization_of_not_mem hb)
  · intro ha
    exact ⟨(mem_localization_iff hq).2 ⟨a, b, hb, rfl⟩, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb),
      (mem_localization_iff hq).2 ⟨b, a, ha, by rw [inv_div]⟩⟩

theorem isUnit_or_isUnit_one_sub_of_mem_localization {A : Subalgebra k K} {q : Ideal A} (hq : q.IsPrime) :
    ∀ x ∈ localizationAt A q, IsUnitIn (localizationAt A q) x ∨ IsUnitIn (localizationAt A q) (1 - x) := by
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (mem_localization_iff hq).1 hx
  by_cases ha : a ∈ q
  · right
    have hba : b - a ∉ q := fun h => hb (by simpa using q.add_mem h ha)
    have := (isUnit_div_localization_iff hq (b - a) b hb).2 hba
    rwa [show (((b - a : A) : K) / b) = 1 - (a : K) / b by
      push_cast; rw [_root_.sub_div, div_self (coe_ne_zero_of_not_mem hb)]] at this
  · exact Or.inl ((isUnit_div_localization_iff hq a b hb).2 ha)

theorem dominates_localization {A S : Subalgebra k K} (hAS : A ≤ S) {q : Ideal A} (hq : q.IsPrime)
    (h : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn S (a : K)) : Dominates S (localizationAt A q) := by
  have hle : localizationAt A q ≤ S := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAS hx
    · exact (not_not.1 (mt (h b).2 hb)).2.2
  refine ⟨hle, ?_⟩
  rintro x ⟨hx, hnu⟩
  refine ⟨hle hx, fun hu => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localization_iff hq).1 hx
  have ha : a ∈ q := by
    by_contra ha; exact hnu ((isUnit_div_localization_iff hq a b hb).2 ha)
  apply (h a).1 ha
  have e : (a : K) = (a : K) / b * b := by rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  rw [e]; exact isUnit_mul hu (not_not.1 (mt (h b).2 hb))

section
variable {L : Type u} [Field L] [Algebra k L] (f : K →ₐ[k] L)

theorem isUnit_comap_iff (S : Subalgebra k L) (x : K) : IsUnitIn (S.comap f) x ↔ IsUnitIn S (f x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

theorem isLocalRing_comap (S : Subalgebra k L) (hS : ∀ x ∈ S, IsUnitIn S x ∨ IsUnitIn S (1 - x)) :
    IsLocalRing (S.comap f) := by
  have : Nontrivial (S.comap f) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hS (f a) a.2 with h | h
  · left; exact (isUnit_coe_iff a).1 ((isUnit_comap_iff f S _).2 h)
  · right
    refine (isUnit_coe_iff (1 - a)).1 ((isUnit_comap_iff f S _).2 ?_)
    have e : f (((1 - a : S.comap f)) : K) = 1 - f a := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_one, map_sub, map_one]
    rw [e]; exact h
end
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)

def valuationLtOneIdeal {A : Type u} [CommRing A] (f : A →+* O) : Ideal A where
  carrier := {a | Vp.v (f a) < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (Vp.le_one _)) ha

theorem mem_valuationIdeal_iff {A : Type u} [CommRing A] (f : A →+* O) (a : A) : a ∈ valuationLtOneIdeal Vp f ↔ Vp.v (f a) < 1 := Iff.rfl

theorem isPrime_valuationIdeal {A : Type u} [CommRing A] (f : A →+* O) : (valuationLtOneIdeal Vp f).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, mem_valuationIdeal_iff]; simp
  · intro a b hab
    rw [mem_valuationIdeal_iff, map_mul, map_mul] at hab
    rw [mem_valuationIdeal_iff, mem_valuationIdeal_iff]
    by_contra h; push Not at h
    exact absurd hab (not_lt.2 (by simpa using mul_le_mul h.1 h.2 zero_le_one (by positivity)))

theorem v_eq_one_of_isUnit {x : O} (hx : IsUnit x) : Vp.v x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h := congrArg Vp.v u.mul_inv
  rw [map_mul, map_one] at h
  refine le_antisymm (Vp.le_one _) ?_
  calc (1 : NNReal) = Vp.v u * Vp.v ((u⁻¹ : Oˣ) : O) := h.symm
    _ ≤ Vp.v u * 1 := mul_le_mul_of_nonneg_left (Vp.le_one _) (by positivity)
    _ = _ := mul_one _

theorem v_le_of_mem_span_singleton {x c : O} (h : x ∈ Ideal.span {c}) : Vp.v x ≤ Vp.v c := by
  obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul]; exact mul_le_of_le_one_left (by positivity) (Vp.le_one _)

theorem v_lt_one_iff_of_v_sub_lt_one {x y : O} (h : Vp.v (x - y) < 1) : Vp.v x < 1 ↔ Vp.v y < 1 := by
  constructor
  · intro hx
    have e : y = x - (x - y) := by ring
    rw [e]; exact lt_of_le_of_lt (Vp.v.map_sub _ _) (max_lt hx h)
  · intro hy
    have e : x = (x - y) + y := by ring
    rw [e]; exact lt_of_le_of_lt (Vp.v.map_add _ _) (max_lt h hy)
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}

theorem le_tiltAffineRing (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : TD.AAb ≤ CD.D.Rb := by
  rw [CD.hRb]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

def inclusionTiltChartAlgebra (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : TD.AAb →+* CD.D.Rb := (Subalgebra.inclusion (le_tiltAffineRing CD)).toRingHom

theorem coe_inclusion_apply (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (b : TD.AAb) : ((inclusionTiltChartAlgebra CD b : CD.D.Rb) : TD.Kb) = b := rfl

theorem isUnit_tiltDenominator (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : IsUnit (inclusionTiltChartAlgebra CD CD.hb) := by
  refine isUnit_iff_exists_inv.2 ⟨⟨(CD.hb : TD.Kb)⁻¹, by rw [CD.hRb]; exact Algebra.subset_adjoin (Or.inr rfl)⟩, ?_⟩
  exact Subtype.ext (mul_inv_cancel₀ CD.hb_ne)

def restrictToTiltChartAlgebra (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (φ : CD.D.Rb →+* O) : TD.AAb →+* O := φ.comp (inclusionTiltChartAlgebra CD)

theorem apply_eq_comp_inclusion (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (φ : CD.D.Rb →+* O) (b : TD.AAb) : restrictToTiltChartAlgebra CD φ b = φ (inclusionTiltChartAlgebra CD b) := rfl

theorem inclusion_eq_uniformizer (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (b : TD.AAb) (hb : (b : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i) :
    inclusionTiltChartAlgebra CD b = CD.D.πRb :=
  Subtype.ext (by rw [coe_inclusion_apply, ReductionModUniformizer.coe_uniformizer_eq_prod_coord_pow]; exact hb)

theorem exists_isPrime_mem_iff_v_lt_one (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (φ : CD.D.Rb →+* O) (hπ : Vp.v (φ CD.D.πRb) < 1) :
    ∃ q : Ideal TD.AA, q.IsPrime ∧ ∀ (a : TD.AA) (b : TD.AAb),
      TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (a ∈ q ↔ Vp.v (restrictToTiltChartAlgebra CD φ b) < 1) := by
  have hle : Ideal.span {∏ i, TD.XbA i ^ TD.α i} ≤ valuationLtOneIdeal Vp (restrictToTiltChartAlgebra CD φ) := by
    rw [Ideal.span_singleton_le_iff_mem]
    show Vp.v (φ (inclusionTiltChartAlgebra CD _)) < 1
    rw [inclusion_eq_uniformizer CD _ (by simp)]; exact hπ
  obtain ⟨Q, hQ, -, h⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GradedChartCover.exists_isPrime_of_quotient_ringEquiv TD.residueEquiv _ (isPrime_valuationIdeal Vp _) hle
  exact ⟨Q, hQ, fun a b e => h a b e⟩

theorem denominator_not_mem (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (ψ : TD.AAb →+* O) (φc : CD.D.Rb →+* O) (hψ : ∀ b, ψ b = φc (inclusionTiltChartAlgebra CD b))
    (q : Ideal TD.AA) (hq : ∀ (a : TD.AA) (b : TD.AAb),
      TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b → (a ∈ q ↔ Vp.v (ψ b) < 1)) : CD.g ∉ q := by
  rw [hq _ _ CD.hκ, hψ, v_eq_one_of_isUnit Vp ((isUnit_tiltDenominator CD).map φc)]
  exact lt_irrefl _

theorem embedding_coe_mem (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (a : CD.zc.A) : TD.ι (a : KV) ∈ CD.D.R := by
  rw [CD.P.hR]
  refine Algebra.subset_adjoin (Or.inl ?_)
  rw [CD.P.hB₀]
  exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, Set.mem_univ _, rfl⟩)))

theorem le_localization_of_denominator_not_mem (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) {q : Ideal TD.AA} (hg : CD.g ∉ q) :
    CD.D.R ≤ localizationAt TD.AA q := by
  rw [CD.hR]; unfold adjoinInverse; rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact le_localization _ _ hx
  · rw [Set.mem_singleton_iff.1 hx]; exact (isUnit_localization_of_not_mem hg).2.2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination
