import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements
import ResolutionCharZero.ForMathlib.Derivation

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus

section Coord

variable {k B L : Type*} [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Field L] [Algebra B L]
  [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]

noncomputable def extendDerivationToFractionField (δ : Derivation k B B) : Derivation k L L :=
  δ.localizationMap (S' := L) (nonZeroDivisors B)

theorem extendsDerivation_extendDerivationToFractionField (δ : Derivation k B B) : ExtendsDerivation (extendDerivationToFractionField (L := L) δ) δ := fun b =>
  Derivation.localizationMap_algebraMap δ (nonZeroDivisors B) b

theorem extendsDerivation_unique {θ θ' : Derivation k L L} {δ : Derivation k B B} (h : ExtendsDerivation θ δ)
    (h' : ExtendsDerivation θ' δ) : θ = θ' :=
  Derivation.localization_ext (nonZeroDivisors B) (fun b => by rw [h b, h' b])

theorem finset_sum_derivation_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι)
    (f : ι → Derivation k A A) (x : A) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

variable {ι : Type*} [Fintype ι]

theorem extendsDerivation_sum_smul (δ : ι → Derivation k B B) (r : ι → B) :
    ExtendsDerivation (∑ j, algebraMap B L (r j) • extendDerivationToFractionField (L := L) (δ j)) (∑ j, r j • δ j) := by
  intro x
  rw [finset_sum_derivation_apply, finset_sum_derivation_apply, map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, extendsDerivation_extendDerivationToFractionField, map_mul]

variable (TT : Submodule B (Derivation k B B)) (bs : Module.Basis ι B TT)

noncomputable def extendedBasisDerivation (j : ι) : Derivation k L L := extendDerivationToFractionField (L := L) ((bs j : TT) : Derivation k B B)

theorem extendedBasisDerivation_mem_fractionFieldExtensions (j : ι) : extendedBasisDerivation (L := L) TT bs j ∈ fractionFieldExtensions (L := L) TT :=
  ⟨(bs j : Derivation k B B), (bs j).2, extendsDerivation_extendDerivationToFractionField _⟩

theorem coe_eq_sum_basis_repr (t : TT) :
    (t : Derivation k B B) = ∑ j, bs.repr t j • ((bs j : TT) : Derivation k B B) := by
  conv_lhs => rw [← bs.sum_repr t]
  rw [Submodule.coe_sum]
  rfl

theorem extendsDerivation_sum_repr_extendedBasisDerivation (t : TT) :
    ExtendsDerivation (∑ j, algebraMap B L (bs.repr t j) • extendedBasisDerivation (L := L) TT bs j) (t : Derivation k B B) := by
  rw [coe_eq_sum_basis_repr TT bs t]
  exact extendsDerivation_sum_smul _ _

theorem exists_coords_extendedBasisDerivation {θ : Derivation k L L} (hθ : θ ∈ Submodule.span L (fractionFieldExtensions (L := L) TT)) :
    ∃ c : ι → L, θ = ∑ j, c j • extendedBasisDerivation (L := L) TT bs j := by
  have hle : Submodule.span L (fractionFieldExtensions (L := L) TT) ≤
      Submodule.span L (Set.range (extendedBasisDerivation (L := L) TT bs)) := by
    rw [Submodule.span_le]
    rintro D ⟨t, ht, hD⟩
    rw [extendsDerivation_unique hD (extendsDerivation_sum_repr_extendedBasisDerivation TT bs ⟨t, ht⟩)]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 (hle hθ)
  exact ⟨c, hc.symm⟩

theorem extendedBasisDerivation_coords_eq_zero (c : ι → L) (h : ∑ j, c j • extendedBasisDerivation (L := L) TT bs j = 0) : c = 0 := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors B) Finset.univ c
  choose b hb using fun j => hd j (Finset.mem_univ j)
  have hsum : ∑ j, algebraMap B L (b j) • extendedBasisDerivation (L := L) TT bs j = 0 := by
    have : ∀ j, algebraMap B L (b j) • extendedBasisDerivation (L := L) TT bs j = (algebraMap B L (d : B)) • (c j • extendedBasisDerivation (L := L) TT bs j) := by
      intro j
      rw [hb j, smul_smul, Algebra.smul_def]
    simp_rw [this]
    rw [← Finset.smul_sum, h, smul_zero]
  have hext := extendsDerivation_sum_smul (L := L) (fun j => ((bs j : TT) : Derivation k B B)) b
  have hT : (∑ j, b j • bs j : TT) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    ext x
    apply IsFractionRing.injective B L
    have hx := hext x
    simp only [extendedBasisDerivation] at hsum
    rw [hsum] at hx
    rw [Derivation.zero_apply, map_zero]
    have : (∑ i, ((b i • bs i : TT) : Derivation k B B)) = ∑ j, b j • ((bs j : TT) : Derivation k B B) := rfl
    rw [this, ← hx]
    simp
  have hb0 := Fintype.linearIndependent_iff.1 bs.linearIndependent b hT
  funext j
  have h1 := hb j
  rw [hb0 j, map_zero, Algebra.smul_def] at h1
  have hd0 : algebraMap B L (d : B) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  exact (mul_eq_zero.1 h1.symm).resolve_left hd0

theorem extendedBasisDerivation_coords_unique {c c' : ι → L}
    (h : ∑ j, c j • extendedBasisDerivation (L := L) TT bs j = ∑ j, c' j • extendedBasisDerivation (L := L) TT bs j) : c = c' := by
  have := extendedBasisDerivation_coords_eq_zero TT bs (c - c') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.1 this

theorem addValuation_sum_nonneg (μ : AddValuation L (WithTop ℤ)) {κ : Type*} (s : Finset κ) (x : κ → L)
    (hx : ∀ i ∈ s, 0 ≤ μ (x i)) : 0 ≤ μ (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (hx a (Finset.mem_insert_self a s))
      (ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)))) (AddValuation.map_add μ _ _)

theorem coords_nonneg_of_inValuationRingSpan (μ : AddValuation L (WithTop ℤ)) (hμB : ∀ b : B, 0 ≤ μ (algebraMap B L b))
    (c : ι → L) (h : InValuationRingSpan μ TT (∑ j, c j • extendedBasisDerivation (L := L) TT bs j)) : ∀ j, 0 ≤ μ (c j) := by
  obtain ⟨n, a, D, ha, hD, heq⟩ := h
  choose t htT hDt using hD
  have hDe : ∀ i, D i = ∑ j, algebraMap B L (bs.repr ⟨t i, htT i⟩ j) • extendedBasisDerivation (L := L) TT bs j := fun i =>
    extendsDerivation_unique (hDt i) (extendsDerivation_sum_repr_extendedBasisDerivation TT bs ⟨t i, htT i⟩)
  have hsum : ∑ i, a i • D i =
      ∑ j, (∑ i, a i * algebraMap B L (bs.repr ⟨t i, htT i⟩ j)) • extendedBasisDerivation (L := L) TT bs j := by
    simp_rw [hDe, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hsum] at heq
  have hc := extendedBasisDerivation_coords_unique TT bs heq
  intro j
  rw [hc]
  refine addValuation_sum_nonneg μ _ _ (fun i _ => ?_)
  rw [AddValuation.map_mul]
  exact add_nonneg (ha i) (hμB _)

theorem inValuationRingSpan_of_coords_nonneg (μ : AddValuation L (WithTop ℤ)) (c : ι → L) (hc : ∀ j, 0 ≤ μ (c j)) :
    InValuationRingSpan μ TT (∑ j, c j • extendedBasisDerivation (L := L) TT bs j) := by
  classical
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => c (e.symm i), fun i => extendedBasisDerivation (L := L) TT bs (e.symm i), fun i => hc _,
    fun i => extendedBasisDerivation_mem_fractionFieldExtensions TT bs _, ?_⟩
  exact (Equiv.sum_comp e.symm (fun j => c j • extendedBasisDerivation (L := L) TT bs j)).symm

end Coord

end Foliation.AllRanks.Local.GoodLocus
