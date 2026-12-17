import Desingularization.FunctorialResolution.JetGroupoidData
import Desingularization.FunctorialResolution.JetGroupoidLocalization.EquationLocalization
import Desingularization.FunctorialResolution.JetGroupoidQuotient.QuotientLocalization
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidFoundations
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeGroupoid
universe u

namespace Desingularization.FunctorialResolution.JetGroupoidExistence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution

noncomputable section

section

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]

theorem commutes_invariantIdeal [IsDomain R] (J : JetPresentation R) (e' : Fin J.rank → ℕ)
    (he' : ∀ s l, J.degree s = J.degree l → e' s = e' l) : ActionCommutes k R J.rank e' (J.basisChangeIdeal k) := by
  intro D _ u x y hx hs ht hm
  have hxI : IsPointOf (J.basisChangeIdeal k) x := fun a ha => hx (le_closureIdeal k R J.rank _ ha)
  obtain ⟨ε, -, -, hε⟩ := (points_of_jetBasisChangeIdeal_iff k R J D x).1 hxI
  have hmat : pointMatrix y = pointMatrix x := by
    rw [hm]
    ext s l
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h0 : pointMatrix x s l = 0
    · rw [h0, mul_zero, zero_mul]
    · have hd := ε.matrix_degree s l (by rwa [hε])
      rw [he' s l hd]
      calc (u : D) ^ e' l * pointMatrix x s l * ((u⁻¹ : Dˣ) : D) ^ e' l
          = pointMatrix x s l * ((u : D) * ((u⁻¹ : Dˣ) : D)) ^ e' l := by ring
        _ = pointMatrix x s l := by rw [Units.mul_inv, one_pow, mul_one]
  rw [groupoidPoint_hom_ext hs ht hmat]
  exact hx

theorem exists_invariant_point [IsDomain R] (J : JetPresentation R) (Λ : Type u) [CommRing Λ] (x : FrameGroupoidRing k R J.rank →+* Λ)
    (hx : IsPointOf (separablePart k R J.rank (J.basisChangeIdeal k)) x) : ∃ ε : J.BasisChange Λ, ε.source = pointSource x ∧ ε.target = pointTarget x ∧ ε.matrix = pointMatrix x := by
  exact (points_of_jetBasisChangeIdeal_iff k R J Λ x).1 (fun a ha => hx (le_closureIdeal k R J.rank _ ha))

end

theorem jet_groupoid_local_of_quotient_sections (hQS : Desingularization.FunctorialResolution.GroupoidQuotient.StableGroupQuotient.{u}) : JetGroupoidDataExists.{u} := by
  intro k R _ _ _ _ _ _ _ J
  obtain ⟨hsub, htor⟩ := jetBasisChangeIdeal_defines_groupoid k R J
  obtain ⟨f₀, hf₀, hsS, htS, hsg, htorS⟩ :=
    generic_smoothness_of_subgroupoids k R J.rank (fun i => (J.degree i).1 + (J.degree i).2)
      (J.basisChangeIdeal k) hsub htor
  have hcomm := commutes_invariantIdeal (k := k) J (fun i => (J.degree i).2) (fun s l h => by rw [h])
  obtain ⟨f, L, N, n₀, ρ, IB, aB, κ, c1, hQC, hst⟩ :=
    hQS k R J.rank (fun i => (J.degree i).1 + (J.degree i).2) (fun i => (J.degree i).2)
      (J.basisChangeIdeal k) f₀ hf₀ hsS htS hsg htorS hcomm
  exact ⟨f₀, f, L, N, n₀, ρ, IB, aB, κ, c1, hf₀, hsS, htS, hsg, htorS, hcomm,
    fun Λ _ _ x hx => exists_invariant_point J Λ x hx, hQC, hst⟩

theorem section_reduces_to_quotient : FrobeniusSectionLiftsResidue.{u} := by
  intro k _ A _ _ IS q m hm κ' σV hκ hσ
  have hle : IS ^ m ≤ IS := Ideal.pow_le_self hm
  have hpow : powerSubalgebra k IS q = Algebra.adjoin k (Set.range fun x : A ⧸ IS => x ^ q) :=
    powerSubalgebra.eq_1 k IS q
  have key : ∀ (a : A ⧸ IS) (_ : a ∈ Algebra.adjoin k (Set.range fun x : A ⧸ IS => x ^ q))
      (h : a ∈ powerSubalgebra k IS q), Ideal.Quotient.mk IS (σV ⟨a, h⟩) = a := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      intro h
      obtain ⟨y, rfl⟩ := hx
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 : Ideal.Quotient.mk (IS ^ m) (σV ⟨_, h⟩) = Ideal.Quotient.mk (IS ^ m) (z ^ q) := by
        rw [hσ]; exact hκ z
      have h2 : Ideal.Quotient.mk IS (σV ⟨_, h⟩) = Ideal.Quotient.mk IS (z ^ q) :=
        Ideal.Quotient.eq.2 (hle (Ideal.Quotient.eq.1 h1))
      rw [h2, map_pow]
    | algebraMap r =>
      intro h
      have e : (⟨algebraMap k (A ⧸ IS) r, h⟩ : powerSubalgebra k IS q) = algebraMap k _ r := rfl
      rw [e, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
    | add x y hx hy ihx ihy =>
      intro h
      have hx' : x ∈ powerSubalgebra k IS q := hpow ▸ hx
      have hy' : y ∈ powerSubalgebra k IS q := hpow ▸ hy
      have e : (⟨x + y, h⟩ : powerSubalgebra k IS q) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e, map_add, map_add, ihx hx', ihy hy']
    | mul x y hx hy ihx ihy =>
      intro h
      have hx' : x ∈ powerSubalgebra k IS q := hpow ▸ hx
      have hy' : y ∈ powerSubalgebra k IS q := hpow ▸ hy
      have e : (⟨x * y, h⟩ : powerSubalgebra k IS q) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [e, map_mul, map_mul, ihx hx', ihy hy']
  intro c
  have hc : Ideal.Quotient.mk IS (σV c) = (c : A ⧸ IS) := by
    obtain ⟨a, h⟩ := c
    exact key a (hpow ▸ h) h
  refine ⟨hc, fun hc0 hmem => hc0 ?_⟩
  have h0 : (c : A ⧸ IS) = 0 := by rw [← hc]; exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  exact Subtype.ext h0

section

variable {k R R' : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

theorem isPt_invariantIdeal_map_iff (φ : R →ₐ[k] R') (J : JetPresentation R) (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' J.rank →+* D) :
    IsPointOf ((J.map (φ : R →+* R')).basisChangeIdeal k) x ↔ IsPointOf (J.basisChangeIdeal k) (x.comp (pairRingMap φ J.rank)) := by
  have hL := points_of_jetBasisChangeIdeal_iff k R' (J.map (φ : R →+* R')) D x
  have hR := points_of_jetBasisChangeIdeal_iff k R J D (x.comp (pairRingMap φ J.rank))
  rw [hL, hR, src_comp_pairRingMap, tgt_comp_pairRingMap, mat_comp_pairRingMap]
  constructor
  · rintro ⟨ε, hs, ht, hm⟩
    refine ⟨JetPresentation.BasisChange.mk (J := J) (ε.source.comp (φ : R →+* R'))
      (ε.target.comp (φ : R →+* R')) ε.matrix ε.matrix_unitCoeff ε.matrix_degree ε.matrix_one
      ε.matrix_mul ε.matrix_levelMap, ?_, ?_, hm⟩
    · show ε.source.comp (φ : R →+* R') = _
      rw [hs]
      rfl
    · show ε.target.comp (φ : R →+* R') = _
      rw [ht]
      rfl
  · rintro ⟨ε₂, hs, ht, hm⟩
    refine ⟨JetPresentation.BasisChange.mk (J := J.map (φ : R →+* R')) (pointSource x) (pointTarget x)
      ε₂.matrix ε₂.matrix_unitCoeff ε₂.matrix_degree ?_ ?_ ?_, rfl, rfl, hm⟩
    · intro s
      have h := ε₂.matrix_one s
      rw [hs, ht] at h
      exact h
    · intro i j hij s
      have h := ε₂.matrix_mul i j hij s
      rw [hs, ht] at h
      exact h
    · intro i s
      have h := ε₂.matrix_levelMap i s
      rw [hs, ht] at h
      exact h

theorem isGroupoidOn_localization [IsDomain R] [IsDomain R'] (φ : R →ₐ[k] R') (f : R)
    (hloc : @IsLocalization.Away R _ f R' _ (φ : R →+* R').toAlgebra) (r : ℕ)
    (I : Ideal (FrameGroupoidRing k R r)) (I' : Ideal (FrameGroupoidRing k R' r))
    (hE : ∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' r →+* D),
      IsPointOf (separablePart k R' r I') x ↔ IsPointOf (separablePart k R r I) (x.comp (pairRingMap φ r)))
    (f₀ : R) (hdvd : f₀ ∣ f) (hg : IsSubgroupoidAway k R r f₀ (separablePart k R r I)) :
    IsSubgroupoidAway k R' r 1 (separablePart k R' r I') := by
  have hunit : IsUnit ((φ : R →+* R') f₀) := by
    obtain ⟨c, rfl⟩ := hdvd
    have h2 : IsUnit ((φ : R →+* R') (f₀ * c)) :=
      @IsLocalization.Away.algebraMap_isUnit R _ R' _ (φ : R →+* R').toAlgebra (f₀ * c) hloc
    rw [map_mul] at h2
    exact isUnit_of_mul_isUnit_left h2
  have hsu : ∀ {D : Type u} [CommRing D] (w : FrameGroupoidRing k R' r →+* D),
      IsUnit (pointSource (w.comp (pairRingMap φ r)) f₀) := by
    intro D _ w
    rw [src_comp_pairRingMap]
    exact hunit.map (pointSource w)
  have htu : ∀ {D : Type u} [CommRing D] (w : FrameGroupoidRing k R' r →+* D),
      IsUnit (pointTarget (w.comp (pairRingMap φ r)) f₀) := by
    intro D _ w
    rw [tgt_comp_pairRingMap]
    exact hunit.map (pointTarget w)
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, ?_, ?_⟩
  · intro D _ x _ hst hm
    refine (hE D x).2 (h1 D (x.comp (pairRingMap φ r)) (hsu x) ?_ ?_)
    · rw [src_comp_pairRingMap, tgt_comp_pairRingMap, hst]
    · rw [mat_comp_pairRingMap, hm]
  · intro D _ x y z _ _ _ hxy hzx hzy hm hx hy
    refine (hE D z).2 (h2 D (x.comp (pairRingMap φ r)) (y.comp (pairRingMap φ r))
      (z.comp (pairRingMap φ r)) (hsu x) (htu x) (htu y) ?_ ?_ ?_ ?_ ((hE D x).1 hx) ((hE D y).1 hy))
    · rw [tgt_comp_pairRingMap, src_comp_pairRingMap, hxy]
    · rw [src_comp_pairRingMap, src_comp_pairRingMap, hzx]
    · rw [tgt_comp_pairRingMap, tgt_comp_pairRingMap, hzy]
    · rw [mat_comp_pairRingMap, mat_comp_pairRingMap, mat_comp_pairRingMap, hm]
  · intro D _ x z _ _ hzx hzt hm hx
    refine (hE D z).2 (h3 D (x.comp (pairRingMap φ r)) (z.comp (pairRingMap φ r)) (hsu x) (htu x)
      ?_ ?_ ?_ ((hE D x).1 hx))
    · rw [src_comp_pairRingMap, tgt_comp_pairRingMap, hzx]
    · rw [tgt_comp_pairRingMap, src_comp_pairRingMap, hzt]
    · rw [mat_comp_pairRingMap, mat_comp_pairRingMap, hm]

end

theorem jet_groupoid_of_localization (hQS : Desingularization.FunctorialResolution.GroupoidQuotient.StableGroupQuotient.{u}) (hEid : GroupoidPointsLocalize.{u}) (hSm : GroupoidSmoothnessLocalizes.{u}) (hQ : QuotientPresentationLocalizes.{u}) : JetGroupoidDataAfterLocalization.{u} := by
  intro k R _ _ _ _ _ _ _ J
  obtain ⟨f₀, f, L, N, n₀, ρ, IB, aB, κ, c1, hf₀, hsS, htS, hsg, htorS, hcomm, hbc, hQC, hst⟩ :=
    jet_groupoid_local_of_quotient_sections hQS k R J
  have hf : f ≠ 0 := hQC.1
  have hdvd : f₀ ∣ f := hQC.2.1
  refine ⟨f, hf, ?_⟩
  intro R' _ _ _ φ hloc
  have hpts : ∀ (D : Type u) [CommRing D] (x : FrameGroupoidRing k R' J.rank →+* D),
      IsPointOf ((J.map (φ : R →+* R')).basisChangeIdeal k) x ↔
        IsPointOf (J.basisChangeIdeal k) (x.comp (pairRingMap φ J.rank)) :=
    fun D _ x => isPt_invariantIdeal_map_iff φ J D x
  have hsep := hEid k R R' φ f hf hloc J.rank (J.basisChangeIdeal k)
    ((J.map (φ : R →+* R')).basisChangeIdeal k) hpts
  obtain ⟨hsS', htS'⟩ := hSm k R R' φ f hf hloc J.rank _ _ hsep f₀ hdvd hsS htS
  obtain ⟨κ', c1', hQC'⟩ :=
    hQ k R R' φ f hloc J.rank (fun i => (J.degree i).2) _ _ hsep f₀ L N n₀ ρ IB aB κ c1 hQC
  obtain ⟨-, htor'⟩ := jetBasisChangeIdeal_defines_groupoid k R' (J.map (φ : R →+* R'))
  exact ⟨L, N, n₀, ρ, IB, aB, κ', c1', one_ne_zero, hsS', htS',
    isGroupoidOn_localization φ f hloc J.rank _ _ hsep f₀ hdvd hsg,
    closureIdeal_preserves_weights _ htor',
    commutes_invariantIdeal (k := k) (J.map (φ : R →+* R')) _ (fun s l h => by rw [h]),
    fun Λ _ _ x hx => exists_invariant_point _ Λ x hx, hQC', hst⟩

theorem jet_groupoid_of_quotient_sections (hQS : Desingularization.FunctorialResolution.GroupoidQuotient.StableGroupQuotient.{u}) : JetGroupoidDataAfterLocalization.{u} := by
  exact jet_groupoid_of_localization hQS JetGroupoidLocalization.equations_localize
    JetGroupoidLocalization.smoothness_localizes JetGroupoidQuotient.quotient_localizes

end

end Desingularization.FunctorialResolution.JetGroupoidExistence
