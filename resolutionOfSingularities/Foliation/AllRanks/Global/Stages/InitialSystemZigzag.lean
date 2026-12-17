import Foliation.AllRanks.Global.Stages.InitialSystemFiniteness
import Foliation.AllRanks.Global.Stages.InitialChartsEtaleOffZ
import Foliation.Compat.Algebra.NormalizationFinite
import Foliation.AllRanks.Global.Stages.PresentationsExist
import Foliation.AllRanks.Global.Stages.PresentationsZigzag
import Foliation.AllRanks.Global.Stages.PresentationsOverEtaleCharts

noncomputable section

set_option linter.style.haveILetI false

universe u v

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages

section zig

variable {T T' : Type u} [CommRing T] [CommRing T']

def pDatumMap (κ : T →+* T') (D : PointedDatum.{u, v} T) : PointedDatum.{u, v} T' := ⟨D.M, D.Δ, D.n, κ.comp D.π⟩

theorem ok_pDatumMap (κ : T →+* T') {D : PointedDatum.{u, v} T} (h : D.IsDatumWithIdealInKer) : (pDatumMap κ D).IsDatumWithIdealInKer :=
  ⟨h.1, fun x hx => by
    have h1 : D.π x = 0 := h.2 hx
    show κ (D.π x) = 0
    rw [h1, map_zero]⟩

theorem isBaseChangeMove_pDatumMap (κ : T →+* T') {D D' : PointedDatum.{u, v} T} (h : IsBaseChangeMove D D') : IsBaseChangeMove (pDatumMap κ D) (pDatumMap κ D') := by
  obtain ⟨σ, hr, g, hg, hD, hR, hπ, hn⟩ := h
  exact ⟨σ, hr, g, hg, hD, hR, by show (κ.comp D'.π).comp σ = κ.comp D.π; rw [RingHom.comp_assoc, hπ], hn⟩

theorem isRestrictionMove_pDatumMap (κ : T →+* T') {D D' : PointedDatum.{u, v} T} (h : IsRestrictionMove D D') :
    IsRestrictionMove (pDatumMap κ D) (pDatumMap κ D') := by
  obtain ⟨x, Y, p, ρ, hres, hπ, hn⟩ := h
  exact ⟨x, Y, p, ρ, hres, by show (κ.comp D'.π).comp p = κ.comp D.π; rw [RingHom.comp_assoc, hπ], hn⟩

theorem isMove_pDatumMap (κ : T →+* T') {D D' : PointedDatum.{u, v} T} (h : IsMove D D') : IsMove (pDatumMap κ D) (pDatumMap κ D') := by
  rcases h with h | h | h | h
  · exact Or.inl (isBaseChangeMove_pDatumMap κ h)
  · exact Or.inr (Or.inl (isBaseChangeMove_pDatumMap κ h))
  · exact Or.inr (Or.inr (Or.inl (isRestrictionMove_pDatumMap κ h)))
  · exact Or.inr (Or.inr (Or.inr (isRestrictionMove_pDatumMap κ h)))

theorem zigzag_pDatumMap (κ : T →+* T') {D D' : PointedDatum.{u, v} T} (h : MoveZigzag D D') : MoveZigzag (pDatumMap κ D) (pDatumMap κ D') := by
  induction h with
  | refl D hD => exact MoveZigzag.refl _ (ok_pDatumMap κ hD)
  | head hD hm _ ih => exact MoveZigzag.head (ok_pDatumMap κ hD) (isMove_pDatumMap κ hm) ih

end zig

section rings

theorem derivation_eq_zero_of_formallyUnramified_module {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R T]
    [Algebra S T] [Algebra.FormallyUnramified S T] [AddCommGroup M] [Module T M] [Module R M] [Module S M]
    [IsScalarTower S T M] (D : Derivation R T M) (hD : ∀ s, D (algebraMap S T s) = 0) : D = 0 := by
  let D' : Derivation S T M :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun s t => by
        simp only [RingHom.id_apply, Algebra.smul_def, D.leibniz, hD, smul_zero, add_zero]
        rw [algebraMap_smul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  ext t
  have h1 := D'.liftKaehlerDifferential_comp_D t
  rw [Subsingleton.elim (KaehlerDifferential.D S T t) 0, map_zero] at h1
  exact h1.symm

end rings

section field

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_etale_extension_derivation_basis {A : Type u} [CommRing A] {A₂ : Subalgebra k E} [Algebra A A₂] [Algebra.Etale A A₂]
    {ρ : ℕ} (δ : Fin ρ → IntDerivation A) (cT : Fin ρ → Fin ρ → Fin ρ → A) (pi : Ideal A)
    (hbrk : ∀ a a' x, δ a (δ a' x) - δ a' (δ a x) = ∑ c, cT a a' c * δ c x)
    (hlog : ∀ a, ∀ x ∈ pi, δ a x ∈ pi)
    (hindE : ∀ w : Fin ρ → E, (∀ y : A, ∑ a, w a * ((algebraMap A A₂ (δ a y) : A₂) : E) = 0) → w = 0) :
    ∃ δ₂ : Fin ρ → IntDerivation A₂, (∀ a x, δ₂ a (algebraMap A A₂ x) = algebraMap A A₂ (δ a x)) ∧
      (∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, algebraMap A A₂ (cT a a' c) * δ₂ c x) ∧
      (∀ a, ∀ x ∈ pi.map (algebraMap A A₂), δ₂ a x ∈ pi.map (algebraMap A A₂)) ∧
      (∀ c : Fin ρ → A₂, (∀ x, ∑ a, c a * δ₂ a x = 0) → c = 0) := by
  have hex : ∀ a, ∃ D' : Derivation ℤ A₂ A₂, D'.compAlgebraMap A = (Algebra.linearMap A A₂).compDer (δ a) :=
    fun a => derivation_ext_of_formallyEtale (R := ℤ) (S := A) (T := A₂) (M := A₂) ((Algebra.linearMap A A₂).compDer (δ a))
  choose δ₂ hδ₂ using hex
  have hext : ∀ a x, δ₂ a (algebraMap A A₂ x) = algebraMap A A₂ (δ a x) := fun a x => by
    have := congrArg (fun D : Derivation ℤ A A₂ => D x) (hδ₂ a)
    simpa using this
  refine ⟨δ₂, hext, ?_, ?_, ?_⟩
  · intro a a' x
    let Dd : Derivation ℤ A₂ A₂ := ⁅δ₂ a, δ₂ a'⁆ - ∑ c, algebraMap A A₂ (cT a a' c) • δ₂ c
    have hDd : ∀ z, Dd z = δ₂ a (δ₂ a' z) - δ₂ a' (δ₂ a z) - ∑ c, algebraMap A A₂ (cT a a' c) * δ₂ c z := by
      intro z
      simp only [Dd, Derivation.sub_apply, Derivation.commutator_apply, sum_smul_der_apply, Derivation.smul_apply,
        smul_eq_mul]
    have h0 : Dd = 0 := derivation_eq_zero_of_formallyUnramified (S := A) Dd (fun s => by
      rw [hDd, hext, hext, hext, hext]
      simp only [hext, ← map_mul, ← map_sum, ← map_sub, hbrk, sub_self, map_zero])
    have := hDd x
    rw [h0, Derivation.zero_apply] at this
    exact (sub_eq_zero.1 this.symm)
  · intro a x hx
    refine Submodule.span_induction (p := fun x _ => δ₂ a x ∈ pi.map (algebraMap A A₂)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨p, hp, rfl⟩
      rw [hext]; exact Ideal.mem_map_of_mem _ (hlog a p hp)
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
    · intro r x hxm hx
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxm)
  · intro c hc
    have hw := hindE (fun a => ((c a : A₂) : E)) (fun y => by
      have h1 := congrArg Subtype.val (hc (algebraMap A A₂ y))
      simp only [hext] at h1
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1)
    funext a
    exact Subtype.ext (congrFun hw a)

theorem exists_pair_of_generators [CharZero k] {A₂ B₂ : Subalgebra k E} (hAB : A₂ ≤ B₂) (hA₂ : A₂.FG) {ρ m : ℕ}
    (δ₂ : Fin ρ → IntDerivation A₂) (cT₂ : Fin ρ → Fin ρ → Fin ρ → A₂) (pi₂ : Ideal A₂)
    (hbrk : ∀ a a' x, δ₂ a (δ₂ a' x) - δ₂ a' (δ₂ a x) = ∑ c, cT₂ a a' c * δ₂ c x)
    (hlog : ∀ a, ∀ x ∈ pi₂, δ₂ a x ∈ pi₂)
    (hind : ∀ c : Fin ρ → A₂, (∀ x, ∑ a, c a * δ₂ a x = 0) → c = 0)
    (b₂ : Fin m → B₂) (hgen : ∀ z ∈ B₂, z ∈ Algebra.adjoin k ((A₂ : Set E) ∪ Set.range (fun i => (b₂ i : E))))
    (halg : ∀ y : E, IsAlgebraic A₂ y) :
    letI := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
    IsLogDerivationPair δ₂ cT₂ pi₂ b₂ := by
  letI := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  haveI : Algebra.FiniteType k A₂ := ⟨(Subalgebra.fg_top A₂).2 hA₂⟩
  refine ⟨inferInstance, inferInstance, Algebra.FiniteType.isNoetherianRing k A₂, ?_, ?_, ?_, ?_,
    hbrk, hlog, hind⟩
  · intro m' hm'
    have h : IsUnit ((m' : k)) := (Nat.cast_ne_zero.2 hm').isUnit
    simpa using h.map (algebraMap k A₂)
  · intro x y h
    exact Subalgebra.inclusion_injective _ h
  · refine ⟨fun y => ?_⟩
    have h := halg (y : E)
    let f : B₂ →ₐ[A₂] E := { B₂.val.toRingHom with commutes' := fun _ => rfl }
    exact (isAlgebraic_algHom_iff f Subtype.val_injective).1 h
  · rw [eq_top_iff]
    intro y _
    have key : Algebra.adjoin k ((A₂ : Set E) ∪ Set.range (fun i => (b₂ i : E))) ≤
        ((Algebra.adjoin A₂ (Set.range b₂)).restrictScalars k).map B₂.val := by
      rw [Algebra.adjoin_le_iff]
      rintro z (hz | ⟨i, rfl⟩)
      · refine ⟨algebraMap A₂ B₂ ⟨z, hz⟩, (Subalgebra.mem_restrictScalars k).2 (Subalgebra.algebraMap_mem _ _), rfl⟩
      · exact ⟨b₂ i, (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin ⟨i, rfl⟩), rfl⟩
    obtain ⟨y', hy', hyy⟩ := key (hgen y y.2)
    have : y' = y := Subtype.ext hyy
    subst this
    exact (Subalgebra.mem_restrictScalars k).1 hy'

theorem exists_fin_generators_of_fg {B : Subalgebra k E} (hB : B.FG) :
    ∃ m : ℕ, ∃ b : Fin m → B, ∀ z ∈ B, z ∈ Algebra.adjoin k (Set.range (fun i => (b i : E))) := by
  classical
  obtain ⟨t, ht⟩ := hB
  have hmem : ∀ z ∈ t, z ∈ B := fun z hz => ht ▸ Algebra.subset_adjoin hz
  refine ⟨t.card, fun i => ⟨(t.equivFin.symm i : E), hmem _ (t.equivFin.symm i).2⟩, fun z hz => ?_⟩
  rw [← ht] at hz
  refine Algebra.adjoin_mono ?_ hz
  intro x hx
  exact ⟨t.equivFin ⟨x, hx⟩, by simp⟩

end field

section bc

open MvPolynomial

theorem isBaseChangeMove_of_basis_change_matrix {A₂ B₂ : Type v} [CommRing A₂] [CommRing B₂] [Algebra A₂ B₂] {ρ m : ℕ} {T : Type u} [CommRing T]
    (δ₂ δ₂' : Fin ρ → IntDerivation A₂) (G : Matrix (Fin ρ) (Fin ρ) A₂) (hG : IsUnit G.det)
    (hrel : ∀ a x, δ₂' a x = ∑ b, G a b * δ₂ b x)
    (cT cT' : Fin ρ → Fin ρ → Fin ρ → A₂) (D0 D0' : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A₂))
    (hD : IsPresentationAction δ₂ D0) (hD' : IsPresentationAction δ₂' D0') (b₂ : Fin m → B₂) (τ : B₂ →+* T) :
    IsBaseChangeMove (presentationPointedDatum cT D0 b₂ τ) (presentationPointedDatum cT' D0' b₂ τ) := by
  let gg : Matrix (Fin (ρ + m)) (Fin (ρ + m)) (MvPolynomial (Fin m) A₂) :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (G.map C) 0 0 1)
  refine ⟨RingHom.id _, rfl, gg, ?_, ?_, (Ideal.map_id _).symm, rfl, rfl⟩
  · show IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (G.map C) 0 0 1)).det
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    have : (G.map C).det = (C : A₂ →+* MvPolynomial (Fin m) A₂) G.det := by rw [RingHom.map_det]; rfl
    rw [this]
    exact hG.map C
  · intro (i : Fin (ρ + m)) (f : MvPolynomial (Fin m) A₂)
    show D0' i f = ∑ j, gg i j * D0 j f
    have hgg : ∀ i j, gg i j = Matrix.fromBlocks (G.map C) 0 0 1 (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) :=
      fun _ _ => rfl
    let Dd : IntDerivation (MvPolynomial (Fin m) A₂) := D0' i - ∑ j, gg i j • D0 j
    have hDd : ∀ p, Dd p = D0' i p - ∑ j, gg i j * D0 j p := fun p => by
      simp only [Dd, Derivation.sub_apply, sum_smul_der_apply, Derivation.smul_apply, smul_eq_mul]
    have key := Presentation.mvPolynomial_derivation_eq_zero Dd ?_ ?_ f
    · rw [hDd] at key; exact sub_eq_zero.1 key
    · intro x
      rw [hDd, Fin.sum_univ_add]
      induction i using Fin.addCases with
      | left a =>
        simp only [hgg, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, hD.1, hD'.1, hrel, map_sum, map_mul, sub_self]
      | right j0 =>
        simp only [hgg, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, hD.2.2.1, hD'.2.2.1, mul_zero, sub_zero]
    · intro k'
      rw [hDd, Fin.sum_univ_add]
      induction i using Fin.addCases with
      | left a =>
        simp only [hgg, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, hD.2.1, hD'.2.1, mul_zero, sub_self]
      | right j0 =>
        simp only [hgg, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, hD.2.2.2, hD'.2.2.2, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          ite_mul, one_mul]
        simp

end bc

section normfg

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem InitialZigzag.normE_fg [CharZero k] (C : Subalgebra k E) (hC : C.FG) : (normE C).FG := by
  classical
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  set L := IntermediateField.adjoin k (C : Set E) with hL
  have hCL : ∀ x ∈ C, x ∈ L := fun x hx => IntermediateField.subset_adjoin k _ hx
  let C' : Subalgebra k L := C.comap (IntermediateField.val L)
  let φ : C' →+* C :=
    { toFun := fun y => ⟨((y : L) : E), y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ' : C →+* C' :=
    { toFun := fun c => ⟨⟨c, hCL c c.2⟩, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmap : C'.map (IntermediateField.val L) = C := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hCL x hx⟩, hx, rfl⟩
  have hC'fg : C'.FG := Subalgebra.fg_of_fg_map C' (IntermediateField.val L) Subtype.val_injective (hmap ▸ hC)
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField C' := by
    intro x
    have hx : (x : E) ∈ IntermediateField.adjoin k (C : Set E) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r, hr, s, hs, hrs⟩ := hx
    rw [Algebra.adjoin_eq] at hr hs
    by_cases hs0 : s = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [hrs, hs0, div_zero]
      simp
    · refine ⟨⟨r, hCL r hr⟩, hr, ⟨s, hCL s hs⟩, hs, ?_, ?_⟩
      · intro h; exact hs0 (congrArg Subtype.val h)
      · apply Subtype.ext
        rw [hrs, IntermediateField.coe_div]
  have hch := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k hC'fg hfrac).1
  have heq : normE C = (normalization C').map (IntermediateField.val L) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hi, ha⟩ := (mem_normE_iff_isIntegral_mem_adjoin C x).1 hx
      refine ⟨⟨x, ha⟩, ?_, rfl⟩
      apply Algebra.subset_adjoin
      show IsIntegral C' (⟨x, ha⟩ : L)
      obtain ⟨p, hpm, hp⟩ := hi
      refine ⟨p.map φ', hpm.map φ', ?_⟩
      have key : ((IntermediateField.val L).toRingHom.comp (algebraMap C' L)).comp φ' = algebraMap C E := by
        ext c; rfl
      apply (IntermediateField.val L).toRingHom.injective
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, key]
      exact hp
    · rintro ⟨y, hy, rfl⟩
      refine (mem_normE_iff_isIntegral_mem_adjoin C _).2 ⟨?_, y.2⟩
      obtain ⟨p, hpm, hp⟩ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 hy
      refine ⟨p.map φ, hpm.map φ, ?_⟩
      have key : (algebraMap C E).comp φ = (IntermediateField.val L).toRingHom.comp (algebraMap C' L) := by
        ext c; rfl
      rw [Polynomial.eval₂_map, key]
      have h2 := congrArg (IntermediateField.val L).toRingHom hp
      rw [Polynomial.hom_eval₂, map_zero] at h2
      exact h2
  rw [heq]
  exact hch.1.map _

theorem InitialZigzag.adjoin_union_fg {A B : Subalgebra k E} (hA : A.FG) (hB : B.FG) :
    (Algebra.adjoin k ((A : Set E) ∪ B)).FG := by
  classical
  obtain ⟨s, hs⟩ := hA
  obtain ⟨t, ht⟩ := hB
  refine ⟨s ∪ t, le_antisymm ?_ ?_⟩
  · rw [Finset.coe_union]
    exact Algebra.adjoin_le (Set.union_subset
      (fun x hx => Algebra.subset_adjoin (Or.inl (hs ▸ Algebra.subset_adjoin hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inr (ht ▸ Algebra.subset_adjoin hx))))
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rw [← hs]
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_left)
    · rw [← ht]
      exact Algebra.adjoin_mono (by rw [Finset.coe_union]; exact Set.subset_union_right)

theorem isNormalDomE_fibreProductNormalization [CharZero k] (K : IntermediateField k E) {B B' : Subalgebra k E}
    (σ : E ≃ₐ[K] E) (hB : B.FG) (hB' : B'.FG) : IsNormalDomE (fibreProductNormalization K B B' σ) :=
  ⟨InitialZigzag.normE_fg _ (InitialZigzag.adjoin_union_fg hB (hB'.map _)), isIntClosedInFracE_normE _⟩

end normfg

section sub

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isEtaleOver_awayE_mul {A C : Subalgebra k E} {g h : E} (hg : g ∈ C) (hh : h ∈ C) (hg0 : g ≠ 0) (hh0 : h ≠ 0)
    (e : IsEtaleOver A (awayE C g)) : IsEtaleOver A (awayE C (g * h)) := by
  rw [InitialCharts.awayE_mul_eq_awayE_awayE C hg hh hg0 hh0]
  exact isEtaleOver_trans e (isEtaleOver_awayE _ h (subalgebra_le_awayE C g hh) hh0)

def subalgebraDerivationOfLeibniz (C : Subalgebra k E) (f : C → E) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hmul : ∀ x y, f (x * y) = (x : E) * f y + (y : E) * f x) : Derivation ℤ C E :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' f hadd)) (fun x y => by
    show f (x * y) = x • f y + y • f x
    rw [hmul]; rfl)

theorem subalgebraDerivationOfLeibniz_apply (C : Subalgebra k E) (f : C → E) (hadd) (hmul) (x : C) : subalgebraDerivationOfLeibniz C f hadd hmul x = f x := rfl

theorem derivation_eq_zero_of_isEtaleOver {S C : Subalgebra k E} (hSC : IsEtaleOver S C) (D : Derivation ℤ C E)
    (hD : ∀ s : S, D (Subalgebra.inclusion hSC.1 s) = 0) : D = 0 := by
  obtain ⟨hle, het⟩ := hSC
  letI : Algebra S C := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.Etale S C := het
  haveI : IsScalarTower S C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact derivation_eq_zero_of_formallyUnramified_module (S := S) D hD

def algEquivRestrictHomOfMapLE (K : IntermediateField k E) (σ : E ≃ₐ[K] E) (C : Subalgebra k E) {D : Subalgebra k E}
    (hle : autImage K σ C ≤ D) : C →+* D where
  toFun x := ⟨σ (x : E), hle ⟨x, x.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' x y := Subtype.ext (map_mul σ (x : E) (y : E))
  map_zero' := Subtype.ext (map_zero σ)
  map_add' x y := Subtype.ext (map_add σ (x : E) (y : E))

theorem etale_of_isEtaleOver_autImage (K : IntermediateField k E) (σ : E ≃ₐ[K] E) {C D : Subalgebra k E}
    (h : IsEtaleOver (autImage K σ C) D) :
    letI := (algEquivRestrictHomOfMapLE K σ C h.1).toAlgebra
    Algebra.Etale C D := by
  obtain ⟨hle, het⟩ := h
  let e : C ≃+* autImage K σ C :=
    { toFun := fun x => ⟨σ (x : E), ⟨x, x.2, rfl⟩⟩
      invFun := fun y => ⟨σ.symm y, by
        obtain ⟨x, hx, hxy⟩ := y.2
        have : σ.symm (y : E) = x := by rw [← hxy]; exact σ.symm_apply_apply x
        rw [this]; exact hx⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply (x : E))
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply (y : E))
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : E) (y : E))
      map_add' := fun x y => Subtype.ext (map_add σ (x : E) (y : E)) }
  letI iCσ : Algebra C (autImage K σ C) := e.toRingHom.toAlgebra
  haveI : Algebra.Etale C (autImage K σ C) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => rfl) : C ≃ₐ[C] autImage K σ C)
  letI iσD : Algebra (autImage K σ C) D := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.Etale (autImage K σ C) D := het
  letI := (algEquivRestrictHomOfMapLE K σ C hle).toAlgebra
  haveI : IsScalarTower C (autImage K σ C) D := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact Algebra.Etale.comp C (autImage K σ C) D

end sub

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def TangentBasesCompatible (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (c c' : CS.ι) (σ : E ≃ₐ[K] E) (θ θ' : Fin ρ → Derivation k E E),
      (∀ a (x : CS.admissibleCover c), ((P.δ c a x : CS.admissibleCover c) : E) = θ a x) →
      (∀ a (x : CS.admissibleCover c'), ((P.δ c' a x : CS.admissibleCover c') : E) = θ' a x) →
      ∀ Q : Ideal (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ), Q.IsPrime →
      ∃ w ∈ (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ), w ∉ idealSet Q ∧ ∃ G : Matrix (Fin ρ) (Fin ρ) E,
        (∀ a b, G a b ∈ awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) w) ∧ G.det ≠ 0 ∧ (G.det)⁻¹ ∈ awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) w ∧
        ∀ a (x : E), σ (θ' a (σ.symm x)) = ∑ b, G a b * θ b x

theorem InitialZigzag.mul_not_mem_idealSet {D : Subalgebra k E} {Q : Ideal D} (hQ : Q.IsPrime) {a b : E} (ha : a ∈ D) (hb : b ∈ D)
    (ha' : a ∉ idealSet Q) (hb' : b ∉ idealSet Q) : a * b ∉ idealSet Q := by
  rintro ⟨y, hy, hyE⟩
  have hy' : y = (⟨a, ha⟩ : D) * ⟨b, hb⟩ := Subtype.ext hyE
  rw [hy'] at hy
  rcases hQ.mem_or_mem hy with h | h
  · exact ha' ⟨_, h, rfl⟩
  · exact hb' ⟨_, h, rfl⟩

theorem InitialZigzag.ne_zero_of_not_mem_idealSet {D : Subalgebra k E} {Q : Ideal D} {a : E} (ha : a ∉ idealSet Q) : a ≠ 0 :=
  fun h => ha (h ▸ zero_mem_idealSet Q)

theorem initialStageZigzagOverFibreJoin_of_etalePairsZigzagConnected_tangentBasesCompatible (Good : CoverGoodness k E) (hEt : EtalePairsZigzagConnected.{u}) (hTB : TangentBasesCompatible Good) : InitialStageZigzagOverFibreJoin Good := by
  intro hk hc hE K halg F X π V Y CS hcov ρ n P hP (c : CS.ι) (c' : CS.ι) σ P'' hP''
  haveI := hc
  haveI := hP''
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have H4 := hcov.2.2.2.2.2.2.2.2.2.2.1
  have hBfg : (CS.chart c).FG := (hcp c).2.2.2.2.2.2.1.1
  have hB'fg : (CS.chart c').FG := (hcp c').2.2.2.2.2.2.1.1
  have hAfg : (CS.admissibleCover c).FG := (hcp c).2.2.1.2.1.1
  have hA'fg : (CS.admissibleCover c').FG := (hcp c').2.2.1.2.1.1
  have hAB : CS.admissibleCover c ≤ CS.chart c := (hcp c).2.2.2.2.2.1
  have hA'B' : CS.admissibleCover c' ≤ CS.chart c' := (hcp c').2.2.2.2.2.1
  have hbaseA : Statement.mapToExtension K (CS.base c) ≤ CS.admissibleCover c := (hcp c).2.2.1.1
  have hBn : IsNormalDomE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) := isNormalDomE_fibreProductNormalization K σ hBfg hB'fg
  have hAn : IsNormalDomE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) := isNormalDomE_fibreProductNormalization K σ hAfg hA'fg
  have hAnBn : (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) ≤ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) := by
    refine normE_le_of_isNormalDomE ?_ hBn
    refine (Algebra.adjoin_mono (Set.union_subset_union (fun x hx => hAB hx)
      (fun x hx => Subalgebra.map_mono hA'B' hx))).trans (self_le_normE _)
  have hBBn : CS.chart c ≤ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) := fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  have hB'Bn : autImage K σ (CS.chart c') ≤ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) := fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))

  have hQA : (P''.comap (Subalgebra.inclusion hAnBn).toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have hpsQA : idealSet (P''.comap (Subalgebra.inclusion hAnBn).toRingHom) = idealSet P'' ∩ ((fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) : Set E) :=
    idealSet_comap_inclusion hAnBn P''
  have hEBfull := (H4 c c' σ).1 P'' hP''
  obtain ⟨hEB, hEB'⟩ := hEBfull
  obtain ⟨hEA, hEA'⟩ := (H4 c c' σ).2 _ hQA

  obtain ⟨θ, -, hθ, -⟩ := (hP c).2.2.2
  obtain ⟨θ', -, hθ', -⟩ := (hP c').2.2.2
  obtain ⟨w, hwA, hwQ, G, hGmem, hGdet0, hGinv, hGrel⟩ :=
    hTB hk hc hE K halg F X π V Y CS hcov P hP c c' σ θ θ' hθ hθ' _ hQA
  obtain ⟨-, gA, hgA, hgAQ, egA⟩ := hEA
  obtain ⟨-, gA', hgA', hgA'Q, egA'⟩ := hEA'
  obtain ⟨-, gB, hgB, hgBQ, egB⟩ := hEB
  obtain ⟨-, gB', hgB', hgB'Q, egB'⟩ := hEB'
  have hgA0 := InitialZigzag.ne_zero_of_not_mem_idealSet hgAQ
  have hgA'0 := InitialZigzag.ne_zero_of_not_mem_idealSet hgA'Q
  have hgB0 := InitialZigzag.ne_zero_of_not_mem_idealSet hgBQ
  have hgB'0 := InitialZigzag.ne_zero_of_not_mem_idealSet hgB'Q
  have hw0 := InitialZigzag.ne_zero_of_not_mem_idealSet hwQ
  obtain ⟨vA, hvAdef⟩ : ∃ v : E, v = gA * gA' * w := ⟨_, rfl⟩
  have hvA : vA ∈ (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) := hvAdef ▸ (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem ((fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem hgA hgA') hwA
  have hvAQ : vA ∉ idealSet (P''.comap (Subalgebra.inclusion hAnBn).toRingHom) := hvAdef ▸
    InitialZigzag.mul_not_mem_idealSet hQA ((fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem hgA hgA') hwA (InitialZigzag.mul_not_mem_idealSet hQA hgA hgA' hgAQ hgA'Q) hwQ
  have hvA0 := InitialZigzag.ne_zero_of_not_mem_idealSet hvAQ
  have hvAP : vA ∉ idealSet P'' := fun h => hvAQ (hpsQA ▸ ⟨h, hvA⟩)
  obtain ⟨vB, hvBdef⟩ : ∃ v : E, v = vA * gB * gB' := ⟨_, rfl⟩
  have hvB : vB ∈ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) := hvBdef ▸ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ).mul_mem ((fibreProductNormalization K (CS.chart c) (CS.chart c') σ).mul_mem (hAnBn hvA) hgB) hgB'
  have hvBP : vB ∉ idealSet P'' := hvBdef ▸ InitialZigzag.mul_not_mem_idealSet hP'' ((fibreProductNormalization K (CS.chart c) (CS.chart c') σ).mul_mem (hAnBn hvA) hgB) hgB'
    (InitialZigzag.mul_not_mem_idealSet hP'' (hAnBn hvA) hgB hvAP hgBQ) hgB'Q
  have hvB0 := InitialZigzag.ne_zero_of_not_mem_idealSet hvBP

  have hA₂B₂ : awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA ≤ awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB := by
    refine InitialCharts.awayE_le_of_le_inv_mem (hAnBn.trans (subalgebra_le_awayE _ _)) ?_
    have : vA⁻¹ = gB * gB' * vB⁻¹ := by rw [hvBdef]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ _ ((fibreProductNormalization K (CS.chart c) (CS.chart c') σ).mul_mem hgB hgB')) (inv_mem_awayE_self _ _)
  have eA : IsEtaleOver (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := by
    have := isEtaleOver_awayE_mul hgA ((fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem hgA' hwA) hgA0 (mul_ne_zero hgA'0 hw0) egA
    rwa [show gA * (gA' * w) = vA by rw [hvAdef]; ring] at this
  have eA' : IsEtaleOver (autImage K σ (CS.admissibleCover c')) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := by
    have := isEtaleOver_awayE_mul hgA' ((fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem hgA hwA) hgA'0 (mul_ne_zero hgA0 hw0) egA'
    rwa [show gA' * (gA * w) = vA by rw [hvAdef]; ring] at this
  have eB : IsEtaleOver (CS.chart c) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := by
    have := isEtaleOver_awayE_mul hgB ((fibreProductNormalization K (CS.chart c) (CS.chart c') σ).mul_mem (hAnBn hvA) hgB') hgB0 (mul_ne_zero hvA0 hgB'0) egB
    rwa [show gB * (vA * gB') = vB by rw [hvBdef]; ring] at this
  have eB' : IsEtaleOver (autImage K σ (CS.chart c')) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := by
    have := isEtaleOver_awayE_mul hgB' ((fibreProductNormalization K (CS.chart c) (CS.chart c') σ).mul_mem (hAnBn hvA) hgB) hgB'0 (mul_ne_zero hvA0 hgB0) egB'
    rwa [show gB' * (vA * gB) = vB by rw [hvBdef]; ring] at this
  have hA₂fg : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA).FG := fg_of_isEtaleOver hAn.1 (isEtaleOver_awayE _ vA hvA hvA0)
  have hB₂fg : (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB).FG := fg_of_isEtaleOver hBn.1 (isEtaleOver_awayE _ vB hvB hvB0)

  letI iAB : Algebra (CS.admissibleCover c) (CS.chart c) := algebraOfLe (P.base_le c)
  letI iAB' : Algebra (CS.admissibleCover c') (CS.chart c') := algebraOfLe (P.base_le c')
  letI iA₂B₂ : Algebra (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := (Subalgebra.inclusion hA₂B₂).toRingHom.toAlgebra
  letI iAA₂ : Algebra (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := (Subalgebra.inclusion eA.1).toRingHom.toAlgebra
  haveI hEAA₂ : Algebra.Etale (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := eA.2
  letI iA'A₂ : Algebra (CS.admissibleCover c') (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := (algEquivRestrictHomOfMapLE K σ (CS.admissibleCover c') eA'.1).toAlgebra
  haveI hEA'A₂ : Algebra.Etale (CS.admissibleCover c') (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := etale_of_isEtaleOver_autImage K σ eA'
  letI iBB₂ : Algebra (CS.chart c) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := (Subalgebra.inclusion eB.1).toRingHom.toAlgebra
  haveI hEBB₂ : Algebra.Etale (CS.chart c) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := eB.2
  letI iB'B₂ : Algebra (CS.chart c') (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := (algEquivRestrictHomOfMapLE K σ (CS.chart c') eB'.1).toAlgebra
  haveI hEB'B₂ : Algebra.Etale (CS.chart c') (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := etale_of_isEtaleOver_autImage K σ eB'
  have hPair := (hP c).1
  have hPair' := (hP c').1

  obtain ⟨δ₂, hext, hbrk₂, hlog₂, hind₂⟩ := exists_etale_extension_derivation_basis (A := CS.admissibleCover c) (A₂ := (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) (P.δ c) (P.structConst c) (P.logIdeal c)
    hPair.lie_eq_sum hPair.logarithmic (fun w' hw' => coeff_eq_zero_of_independent_over_field (P.δ c) hPair.linearIndependent w' hw')
  obtain ⟨δ₂', hext', hbrk₂', hlog₂', hind₂'⟩ := exists_etale_extension_derivation_basis (A := CS.admissibleCover c') (A₂ := (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) (P.δ c') (P.structConst c') (P.logIdeal c')
    hPair'.lie_eq_sum hPair'.logarithmic (fun w' hw' => by
      have h0 := coeff_eq_zero_of_independent_over_field (P.δ c') hPair'.linearIndependent (fun a => σ.symm (w' a)) (fun y => by
        have h1 := congrArg σ.symm (hw' y)
        rw [map_sum, map_zero] at h1
        rw [← h1]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_mul]
        congr 1
        exact (σ.symm_apply_apply _).symm)
      funext a
      have := congrFun h0 a
      simpa using this)

  obtain ⟨m, b₂, hb₂⟩ := exists_fin_generators_of_fg hB₂fg
  have hgen : ∀ z ∈ (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB), z ∈ Algebra.adjoin k ((((awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) : Subalgebra k E) : Set E) ∪ Set.range (fun i => (b₂ i : E))) :=
    fun z hz => Algebra.adjoin_mono Set.subset_union_right (hb₂ z hz)
  have halgA₂ : ∀ y : E, IsAlgebraic (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) y := isAlgebraic_over_of_toE_le K halg (CS.base c) (hcp c).1 _ (hbaseA.trans eA.1)
  have hPair₂ := exists_pair_of_generators hA₂B₂ hA₂fg δ₂ (fun a a' c0 => algebraMap (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (P.structConst c a a' c0))
    ((P.logIdeal c).map (algebraMap (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA))) hbrk₂ hlog₂ hind₂ b₂ hgen halgA₂
  have hPair₂' := exists_pair_of_generators hA₂B₂ hA₂fg δ₂' (fun a a' c0 => algebraMap (CS.admissibleCover c') (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (P.structConst c' a a' c0))
    ((P.logIdeal c').map (algebraMap (CS.admissibleCover c') (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA))) hbrk₂' hlog₂' hind₂' b₂ hgen halgA₂

  letI iBnB₂ : Algebra (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := (Subalgebra.inclusion (subalgebra_le_awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)).toRingHom.toAlgebra
  haveI hlocB : IsLocalization.Away (⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) := awayE_isLocalization_away _ vB hvB hvB0
  have hvBnot : (⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) ∉ P'' := fun h => hvBP ⟨_, h, rfl⟩
  have hdisj : Disjoint (Submonoid.powers (⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) : Set (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) (P'' : Set (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ hj
    exact hvBnot (hP''.mem_of_pow_mem j hj)
  haveI hy : (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) _ P'' hP'' hdisj
  have hyc : (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))).comap (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)) = P'' :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) _ hP'' hdisj

  have Z1 := hEt (A := CS.admissibleCover c) (B := CS.chart c) (A₂ := (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) (B₂ := (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))
    (P.δ c) (P.structConst c) (P.logIdeal c) (P.generators c) δ₂ b₂ hPair hPair₂ hEAA₂ hEBB₂ (fun x => rfl) hext
    (P.polyAction c) (canonicalPresentationAction δ₂) (hP c).2.1 (isPresentationAction_canonicalPresentationAction δ₂) (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))
  have Z2 := hEt (A := CS.admissibleCover c') (B := CS.chart c') (A₂ := (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) (B₂ := (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))
    (P.δ c') (P.structConst c') (P.logIdeal c') (P.generators c') δ₂' b₂ hPair' hPair₂' hEA'A₂ hEB'B₂ (fun x => rfl) hext'
    (P.polyAction c') (canonicalPresentationAction δ₂') (hP c').2.1 (isPresentationAction_canonicalPresentationAction δ₂') (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))

  have hδθ : ∀ b (x : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)), ((δ₂ b x : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) : E) = θ b x := by
    intro b
    have h0 := derivation_eq_zero_of_isEtaleOver eA (subalgebraDerivationOfLeibniz (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (fun x => ((δ₂ b x : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) : E) - θ b x)
      (fun x y => by simp only [map_add, Subalgebra.coe_add]; ring)
      (fun x y => by
        simp only [Derivation.leibniz, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_add]
        ring)) (fun s => by
        rw [subalgebraDerivationOfLeibniz_apply]
        show ((δ₂ b (algebraMap (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) s) : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) : E) - θ b (s : E) = 0
        rw [hext]
        exact sub_eq_zero.2 (hθ b s))
    intro x
    have := congrArg (fun D : Derivation ℤ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) E => D x) h0
    simp only [subalgebraDerivationOfLeibniz_apply, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this
  have hδθ' : ∀ a (x : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)), ((δ₂' a x : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) : E) = σ (θ' a (σ.symm x)) := by
    intro a
    have h0 := derivation_eq_zero_of_isEtaleOver eA' (subalgebraDerivationOfLeibniz (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (fun x => ((δ₂' a x : (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA)) : E) - σ (θ' a (σ.symm x)))
      (fun x y => by simp only [map_add, Subalgebra.coe_add]; ring)
      (fun x y => by
        simp only [Derivation.leibniz, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_add, map_mul, map_add,
          AlgEquiv.apply_symm_apply]
        ring)) (fun s => by
        rw [subalgebraDerivationOfLeibniz_apply]
        obtain ⟨x0, hx0, hsx⟩ := s.2
        have hs : Subalgebra.inclusion eA'.1 s = algebraMap (CS.admissibleCover c') (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) ⟨x0, hx0⟩ := Subtype.ext hsx.symm
        rw [hs, hext']
        show σ ((P.δ c' a ⟨x0, hx0⟩ : CS.admissibleCover c') : E) - σ (θ' a (σ.symm (σ x0))) = 0
        rw [σ.symm_apply_apply, hθ' a ⟨x0, hx0⟩, sub_self])
    intro x
    have := congrArg (fun D : Derivation ℤ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) E => D x) h0
    simp only [subalgebraDerivationOfLeibniz_apply, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this

  have hwle : awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) w ≤ (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := by
    refine InitialCharts.awayE_le_of_le_inv_mem (subalgebra_le_awayE _ _) ?_
    have : w⁻¹ = gA * gA' * vA⁻¹ := by rw [hvAdef]; field_simp
    rw [this]
    exact Subalgebra.mul_mem _ (subalgebra_le_awayE _ _ ((fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ).mul_mem hgA hgA')) (inv_mem_awayE_self _ _)
  let G₂ : Matrix (Fin ρ) (Fin ρ) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) := Matrix.of fun a b => ⟨G a b, hwle (hGmem a b)⟩
  have hG₂det : (algebraMap (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) E) G₂.det = G.det := by
    rw [RingHom.map_det]
    congr 1
  have hG₂ : IsUnit G₂.det := by
    refine isUnit_iff_exists_inv.2 ⟨⟨G.det⁻¹, hwle hGinv⟩, Subtype.ext ?_⟩
    show (algebraMap (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) E) G₂.det * G.det⁻¹ = 1
    rw [hG₂det]; exact mul_inv_cancel₀ hGdet0
  have hrel₂ : ∀ a x, δ₂' a x = ∑ b, G₂ a b * δ₂ b x := fun a x => Subtype.ext (by
    rw [hδθ', hGrel, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Subalgebra.coe_mul, hδθ]
    rfl)
  have Z3 := isBaseChangeMove_of_basis_change_matrix δ₂ δ₂' G₂ hG₂ hrel₂ (fun a a' c0 => algebraMap (CS.admissibleCover c) (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (P.structConst c a a' c0))
    (fun a a' c0 => algebraMap (CS.admissibleCover c') (awayE (fibreProductNormalization K (CS.admissibleCover c) (CS.admissibleCover c') σ) vA) (P.structConst c' a a' c0)) (canonicalPresentationAction δ₂) (canonicalPresentationAction δ₂')
    (isPresentationAction_canonicalPresentationAction δ₂) (isPresentationAction_canonicalPresentationAction δ₂') b₂ (algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))))
  have hok₂ := presentationPointedDatum_ok hPair₂ (isPresentationAction_canonicalPresentationAction δ₂) (algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))))
  have hok₂' := presentationPointedDatum_ok hPair₂' (isPresentationAction_canonicalPresentationAction δ₂') (algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))))
  have Zall := zigzag_trans Z1 (zigzag_trans (zigzag_of_isMove hok₂ hok₂' (Or.inl Z3))
    (zigzag_symm Z2))

  have hvBunit : IsUnit (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (Localization.AtPrime P'') ⟨vB, hvB⟩) :=
    IsLocalization.map_units (Localization.AtPrime P'') (⟨⟨vB, hvB⟩, hvBnot⟩ : P''.primeCompl)
  let κ₁ : (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) →+* Localization.AtPrime P'' := IsLocalization.Away.lift (⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) hvBunit
  have hκ₁ : ∀ z : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ), κ₁ (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) z) = algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (Localization.AtPrime P'') z :=
    fun z => IsLocalization.lift_eq _ z
  have hunit : ∀ s : (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))).primeCompl, IsUnit (κ₁ s) := by
    rintro ⟨s, hs⟩
    obtain ⟨⟨z, ⟨_, ⟨j, rfl⟩⟩⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers (⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ))) s
    have hspec : s * algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) ((⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) ^ j) = algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) z := by
      rw [← hz]; exact IsLocalization.mk'_spec _ _ _
    have hzP : z ∉ P'' := by
      intro hzP
      have h1 : algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) z ∈ P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)) := Ideal.mem_map_of_mem _ hzP
      rw [← hspec] at h1
      rcases hy.mem_or_mem h1 with h2 | h2
      · exact hs h2
      · have h3 : (⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) ^ j ∈ P'' := by
          rw [← hyc]; exact h2
        exact hvBnot (hP''.mem_of_pow_mem j h3)
    have hu : IsUnit (κ₁ s * κ₁ (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) ((⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) ^ j))) := by
      rw [← map_mul]
      rw [show s * algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) ((⟨vB, hvB⟩ : (fibreProductNormalization K (CS.chart c) (CS.chart c') σ)) ^ j) = algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) z from hspec, hκ₁]
      exact IsLocalization.map_units (Localization.AtPrime P'') (⟨z, hzP⟩ : P''.primeCompl)
    exact isUnit_of_mul_isUnit_left hu
  let κ : (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))) →+* Localization.AtPrime P'' := IsLocalization.lift hunit
  have hκ : ∀ z : (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB), κ (algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))) z) = κ₁ z := IsLocalization.lift_eq hunit

  have hmemB : ∀ mm, (RingHom.id E) (((initialStageSystem K P).datum c).π mm) ∈ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) :=
    fun mm => hBBn (MvPolynomial.aeval (P.generators c) mm).2
  have hmemB' : ∀ mm, (σ.toAlgHom.toRingHom) (((initialStageSystem K P).datum c').π mm) ∈ (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) :=
    fun mm => hB'Bn ⟨_, (MvPolynomial.aeval (P.generators c') mm).2, rfl⟩
  have hEBf := (H4 c c' σ).1 P'' hP''
  refine ⟨(fibreProductNormalization K (CS.chart c) (CS.chart c') σ), P'', hP'', le_rfl, hBn, Set.inter_eq_left.2 (by rintro _ ⟨x, -, rfl⟩; exact x.2), hEBf.1, hEBf.2,
    hmemB, hmemB', ?_⟩
  have e1 : (initialStageSystem K P).pointedDatum K c (RingHom.id E) (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) hmemB P'' = pDatumMap κ (presentationPointedDatum (P.structConst c) (P.polyAction c) (P.generators c)
      ((algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))))).comp (algebraMap (CS.chart c) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))) := by
    show (PointedDatum.mk (MvPolynomial (Fin n) (CS.admissibleCover c)) (presentationDatum (P.structConst c) (P.polyAction c) (P.generators c)) n _ :
      PointedDatum (Localization.AtPrime P'')) = PointedDatum.mk _ _ n _
    congr 1
    apply RingHom.ext
    intro f
    show algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (Localization.AtPrime P'') ⟨_, hmemB f⟩ =
      κ (algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))) (algebraMap (CS.chart c) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (MvPolynomial.aeval (P.generators c) f)))
    rw [hκ, show algebraMap (CS.chart c) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (MvPolynomial.aeval (P.generators c) f) = algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) ⟨_, hmemB f⟩ from rfl,
      hκ₁]
  have e2 : (initialStageSystem K P).pointedDatum K c' (σ.toAlgHom.toRingHom) (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) hmemB' P'' = pDatumMap κ (presentationPointedDatum (P.structConst c') (P.polyAction c') (P.generators c')
      ((algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB))))).comp (algebraMap (CS.chart c') (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))) := by
    show (PointedDatum.mk (MvPolynomial (Fin n) (CS.admissibleCover c')) (presentationDatum (P.structConst c') (P.polyAction c') (P.generators c')) n _ :
      PointedDatum (Localization.AtPrime P'')) = PointedDatum.mk _ _ n _
    congr 1
    apply RingHom.ext
    intro f
    show algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (Localization.AtPrime P'') ⟨_, hmemB' f⟩ =
      κ (algebraMap (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (Localization.AtPrime (P''.map (algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB)))) (algebraMap (CS.chart c') (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (MvPolynomial.aeval (P.generators c') f)))
    rw [hκ, show algebraMap (CS.chart c') (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) (MvPolynomial.aeval (P.generators c') f) = algebraMap (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) (awayE (fibreProductNormalization K (CS.chart c) (CS.chart c') σ) vB) ⟨_, hmemB' f⟩ from rfl,
      hκ₁]
  rw [e1, e2]
  exact zigzag_pDatumMap κ Zall

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem initialStageEtalePrimeFinished_holds (Good : CoverGoodness k E) : InitialStageEtalePrimeFinished Good := initialStageEtalePrimeFinished_of_etalePairsZigzagConnected Good etalePairsZigzagConnected_holds.{u}

theorem initialStageZigzagOverFibreJoin_of_tangentBasesCompatible (Good : CoverGoodness k E) (hTB : TangentBasesCompatible Good) : InitialStageZigzagOverFibreJoin Good :=
  initialStageZigzagOverFibreJoin_of_etalePairsZigzagConnected_tangentBasesCompatible Good etalePairsZigzagConnected_holds.{u} hTB

theorem initialStageSystemExists_of_tangentBasesCompatible (Good : CoverGoodness k E) (hTB : TangentBasesCompatible Good) (hPin : InitialStageDerivationsLift Good) (hPg : InitialStageLiftsAtDivisorialValuations Good) :
    InitialStageSystemExists Good :=
  initialStageSystemExists_of_coveredPairChartEtaleOffZ Good (coveredPairChartEtaleOffZ_holds Good) (initialStageZigzagOverFibreJoin_of_tangentBasesCompatible Good hTB) (initialStageEtalePrimeFinished_holds Good) hPin hPg

end Foliation.AllRanks.Global.Stages
