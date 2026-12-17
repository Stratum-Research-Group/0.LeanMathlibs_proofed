import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.RegularLocalRingLogRegular
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DimensionFormulaAtPoint
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold
import Mathlib.FieldTheory.FinTrdeg
universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes IsLocalRing

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPBasis_residue_of_isResidueFieldPBasis (p : ℕ) [Fact p.Prime] (R : Subalgebra k K) [IsLocalRing R] [CharP R p] {d : ℕ}
    (W : Fin d → K) (hW : IsResidueFieldPBasis p R W) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => residue R ⟨W i, hW.1 i⟩) := by
  intro xb
  obtain ⟨x, rfl⟩ := residue_surjective xb
  obtain ⟨c, hc, hx⟩ := hW.2.1 x x.2
  have e : (x : K) - ∑ β, (∏ i, W i ^ (β i : ℕ)) * c β ^ p =
      ((x - ∑ β, (∏ i, (⟨W i, hW.1 i⟩ : R) ^ (β i : ℕ)) * (⟨c β, hc β⟩ : R) ^ p : R) : K) := by
    push_cast; rfl
  rw [e, coe_mem_nonUnits_iff, ← residue_eq_zero_iff, map_sub, sub_eq_zero, map_sum] at hx
  simp only [map_mul, map_prod, map_pow] at hx
  refine ⟨fun β => residue R ⟨c β, hc β⟩, ?_, ?_⟩
  · rw [hx]
    simp only [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
  · intro a ha
    choose al hal using fun β => residue_surjective (a β)
    have hdiff := hW.2.2 (fun β => (al β : K) - c β) (fun β => sub_mem (al β).2 (hc β)) ?_
    · funext β
      have h1 := (coe_mem_nonUnits_iff R (al β - ⟨c β, hc β⟩)).1 (by simpa using hdiff β)
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
      rw [← hal β, h1]
    · have e : ∑ β, (∏ i, W i ^ (β i : ℕ)) * ((al β : K) - c β) ^ p =
          ((∑ β, (∏ i, (⟨W i, hW.1 i⟩ : R) ^ (β i : ℕ)) * (al β - ⟨c β, hc β⟩) ^ p : R) : K) := by
        push_cast; rfl
      rw [e, coe_mem_nonUnits_iff, ← residue_eq_zero_iff, map_sum]
      simp only [map_mul, map_prod, map_pow, map_sub, sub_pow_char, hal, mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have h2 : residue R x = ∑ β, (∏ i, residue R ⟨W i, hW.1 i⟩ ^ (β i : ℕ)) * a β ^ p := ha
      rw [← h2, hx]

theorem span_eq_maximalIdeal_of_nonUnits_eq_spanIn (R : Subalgebra k K) [IsLocalRing R] (s : Set R)
    (h : Desingularization.LogRegularModels.nonUnits R = Desingularization.LogRegularModels.spanIn R ((fun x : R => (x : K)) '' s)) : Ideal.span s = maximalIdeal R := by
  ext x
  rw [← coe_mem_nonUnits_iff, h, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
  have e : (fun x : R => (x : K)) '' s = (Algebra.linearMap R K) '' s := rfl
  rw [e, Submodule.span_image, Submodule.mem_map]
  constructor
  · intro hx; exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rw [← this]; exact hy

theorem radical_singleton_subset_of_pow_mem (R : Subalgebra k K) {a b : K} (N : ℕ) (hN : a ^ N ∈ Desingularization.LogRegularModels.spanIn R {b}) :
    Desingularization.LogRegularModels.radical R {a} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n * N, ?_⟩
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hn
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hN
  refine Submodule.mem_span_singleton.2 ⟨s ^ N * t, ?_⟩
  calc (s ^ N * t) • b = s ^ N • (t • b) := mul_smul _ _ _
    _ = s ^ N • a ^ N := by rw [ht]
    _ = (s • a) ^ N := (smul_pow s a N).symm
    _ = f ^ (n * N) := by rw [hs, pow_mul]

theorem coe_prod_zpow_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    ((∏ i, e i ^ (a + b) i : Kˣ) : K) = ((∏ i, e i ^ a i : Kˣ) : K) * ((∏ i, e i ^ b i : Kˣ) : K) := by
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add]

theorem coe_prod_zpow_mem_of_nonneg (R : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, (e i : K) ∈ R) (b : Fin r → ℤ)
    (hb : ∀ i, 0 ≤ b i) : ((∏ i, e i ^ b i : Kˣ) : K) ∈ R := by
  rw [coe_prod_zpow_of_nonneg e b hb]
  exact prod_mem fun l _ => pow_mem (he l) _

theorem mem_spanIn_singleton_of_eq_mul (R : Subalgebra k K) {a b t : K} (ht : t ∈ R) (h : a = t * b) :
    a ∈ Desingularization.LogRegularModels.spanIn R {b} := by
  refine Submodule.mem_span_singleton.2 ⟨⟨t, ht⟩, ?_⟩
  rw [Algebra.smul_def, h]; rfl

theorem isRegularLocalRing_of_isStrictNormalCrossingsFFinite (p : ℕ) [Fact p.Prime] [CharP k p] [Desingularization.LogResolution.FrobeniusFinite k]
    (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) (hFO : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteOfHasPDegree.{u} p)
    (hPF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} p) (hDim : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint.{u} k)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R] (hR : IsPoint R) (hS : IsStrictNormalCrossingsFFinite π R) :
    IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
      Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
      Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)} := by
  obtain ⟨C, hQ⟩ := hS
  haveI : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP (ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap k (ResidueField R)).injective p
  have hpK : ringExpChar K = p := ringExpChar.eq K p
  have hpt := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k).pt hR
  haveI : IsNoetherianRing R := hpt.2.2.2.1
  haveI : IsFractionRing R K := isFractionRing_of_isPoint R hR
  haveI : Algebra.EssFiniteType k R := hpt.2.2.2.2.2.2
  haveI : Algebra.EssFiniteType R K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  haveI : Algebra.EssFiniteType k (ResidueField R) :=
    inferInstanceAs (Algebra.EssFiniteType k (R ⧸ maximalIdeal R))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg k K = n := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  obtain ⟨h, d', hh, hd', hsum⟩ := hDim K R n hR hn
  obtain ⟨⟨e0, he0⟩, -⟩ := hFF k (Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP k p)
  have hK1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (e0 + n) := hPF k K e0 n he0 hn
  have hk1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p (ResidueField R) (e0 + d') := hPF k (ResidueField R) e0 d' he0 hd'
  have hres : IsResidueFieldPBasis p R C.W := by have := C.res; rw [hpK] at this; exact this
  have hk2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p (ResidueField R) C.d := ⟨_, isPBasis_residue_of_isResidueFieldPBasis p R C.W hres⟩
  have hK2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (C.r + C.c + C.d) := by
    have := C.dim; rw [hpK] at this; exact this
  have hκF := isFrobeniusFinite_residueField p R (isFrobeniusFinite_of_isPoint p R hR)
  have u1 := (hFF (ResidueField R) hκF).2 _ _ hk1 hk2
  have u2 := (hFF K (hFO K (e0 + n) hK1)).2 _ _ hK1 hK2
  have hrc : C.r + C.c = h := by omega
  have hgen : ∀ f ∈ ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y : Set K),
      f ∈ R := by
    intro f hf
    have : f ∈ Desingularization.LogRegularModels.nonUnits R := by rw [C.maxl]; exact Submodule.subset_span hf
    exact this.1
  have hsQ : ∀ i : Fin C.r, (Pi.single i (1 : ℤ) : Fin C.r → ℤ) ∈ C.Q := fun i => (hQ _).2 fun l => by
    by_cases hl : l = i <;> simp [Pi.single_apply, hl]
  have hs0 : ∀ i : Fin C.r, (Pi.single i (1 : ℤ) : Fin C.r → ℤ) ≠ 0 := by
    intro i h0; have := congrFun h0 i; simp at this
  have he : ∀ i, (C.e i : K) ∈ R := fun i =>
    hgen _ (Or.inl ⟨_, hsQ i, hs0 i, (coe_prod_zpow_single C.e i).symm⟩)
  have hy : ∀ j, C.y j ∈ R := fun j => hgen _ (Or.inr ⟨j, rfl⟩)
  let z : Fin (C.r + C.c) → R := Fin.append (fun i => ⟨C.e i, he i⟩) (fun j => ⟨C.y j, hy j⟩)
  have hz : (fun x : R => (x : K)) '' Set.range z = Set.range (fun i => (C.e i : K)) ∪ Set.range C.y := by
    ext f
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · left; exact ⟨i, by simp [z, Fin.append_left]⟩
      · right; exact ⟨j, by simp [z, Fin.append_right]⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, ⟨Fin.castAdd C.c i, rfl⟩, by simp [z, Fin.append_left]⟩
      · exact ⟨_, ⟨Fin.natAdd C.r j, rfl⟩, by simp [z, Fin.append_right]⟩
  have hspan : Ideal.span (Set.range z) = maximalIdeal R := by
    refine span_eq_maximalIdeal_of_nonUnits_eq_spanIn R _ ?_
    rw [C.maxl, hz]
    unfold Desingularization.LogRegularModels.spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · have ha' := (hQ a).1 ha
        obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h0; push_neg at h0; exact ha0 (funext h0)
        set b : Fin C.r → ℤ := a - Pi.single i 1 with hb
        have hb0 : ∀ l, 0 ≤ b l := by
          intro l
          by_cases hl : l = i
          · subst hl; simp [hb]; have := ha' l; omega
          · simp [hb, Pi.single_apply, hl]; exact ha' l
        have hsplit : a = b + Pi.single i 1 := by rw [hb]; abel
        rw [hsplit, coe_prod_zpow_add, coe_prod_zpow_single]
        have hmem := coe_prod_zpow_mem_of_nonneg R C.e he _ hb0
        have : ((∏ l, C.e l ^ b l : Kˣ) : K) * (C.e i : K) =
            (⟨_, hmem⟩ : R) • (C.e i : K) := by rw [Algebra.smul_def]; rfl
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro f (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Or.inl ⟨_, hsQ i, hs0 i, (coe_prod_zpow_single C.e i).symm⟩)
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  have hdim : ringKrullDim R = ((C.r + C.c : ℕ) : WithBot ℕ∞) := by rw [hh, hrc]
  have hreg : IsRegularLocalRing R := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R ?_
    rw [hdim, ← hspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range z)
    have h2 : (Set.range z).ncard ≤ C.r + C.c := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le).trans ?_
      simp
    exact_mod_cast h1.trans h2
  refine ⟨hreg, C.r + C.c, z, Finset.univ.image (Fin.castAdd C.c), hspan, hdim, ?_⟩
  obtain ⟨a₀, ha₀, hdom, hrad⟩ := C.bdry
  have ha₀' := (hQ a₀).1 ha₀
  have hpos : ∀ i, 1 ≤ a₀ i := by
    intro i
    obtain ⟨N, hN⟩ := hdom _ (hsQ i)
    have := (hQ _).1 hN i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at this
    have h0 := ha₀' i
    by_contra hlt
    push_neg at hlt
    have : a₀ i = 0 := by omega
    simp [this] at *
  have hE : ((∏ i ∈ Finset.univ.image (Fin.castAdd C.c), z i : R) : K) =
      ((∏ i, C.e i ^ (fun _ => (1 : ℤ)) i : Kˣ) : K) := by
    rw [Finset.prod_image (fun x _ y _ hxy => Fin.castAdd_injective _ _ hxy)]
    rw [SubmonoidClass.coe_finsetProd, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [z, Fin.append_left]
  rw [hrad, hE]
  apply le_antisymm
  · refine radical_singleton_subset_of_pow_mem R 1 ?_
    rw [pow_one]
    have hsplit : a₀ = (a₀ - fun _ => 1) + fun _ => 1 := by abel
    refine mem_spanIn_singleton_of_eq_mul R (coe_prod_zpow_mem_of_nonneg R C.e he (a₀ - fun _ => 1) fun i => ?_) ?_
    · simp only [Pi.sub_apply]; have := hpos i; omega
    · conv_lhs => rw [hsplit]
      rw [coe_prod_zpow_add]
  · refine radical_singleton_subset_of_pow_mem R (∑ i, (a₀ i).toNat) ?_
    set N := ∑ i, (a₀ i).toNat
    have hle : ∀ i, a₀ i ≤ N := by
      intro i
      have h1 : (a₀ i).toNat ≤ N :=
        Finset.single_le_sum (f := fun l => (a₀ l).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 := Int.toNat_of_nonneg (ha₀' i)
      omega
    have hpow : ((∏ i, C.e i ^ (fun _ => (1 : ℤ)) i : Kˣ) : K) ^ N =
        ((∏ i, C.e i ^ (fun _ => (N : ℤ)) i : Kˣ) : K) := by
      rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_mul, one_mul]
    rw [hpow]
    have hsplit : (fun _ => (N : ℤ)) = ((fun _ => (N : ℤ)) - a₀) + a₀ := by abel
    refine mem_spanIn_singleton_of_eq_mul R (coe_prod_zpow_mem_of_nonneg R C.e he ((fun _ => (N : ℤ)) - a₀) fun i => ?_) ?_
    · simp only [Pi.sub_apply]; have := hle i; omega
    · conv_lhs => rw [hsplit]
      rw [coe_prod_zpow_add]

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes IsLocalRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.RegularPointGood

theorem sncImpliesRegular_of_dimensionFormulaAtPoint (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p) (hFO : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteOfHasPDegree.{u} p)
    (hPF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} p) (hDim : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint.{u} k) : SncImpliesRegular.{u} k := by
  intro K _ _ π R _ hR hS
  exact isRegularLocalRing_of_isStrictNormalCrossingsFFinite p hFF hFO hPF hDim π R hR hS

theorem sncIffRegularMonomialBoundary_of_dimensionFormulaAtPoint (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hReg : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeFractionRingRegularLocal.{u} p) (hFF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasUniquePDegreeOfFrobeniusFinite.{u} p)
    (hFO : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteOfHasPDegree.{u} p) (hPF : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PDegreeAddTrdeg.{u} p)
    (hDim : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.DimensionFormulaAtPoint.{u} k) : SncIffRegularMonomialBoundary.{u} k :=
  sncIffRegularMonomialBoundary_of_sncImpliesRegular k p hReg hFF (sncImpliesRegular_of_dimensionFormulaAtPoint k p hFF hFO hPF hDim)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
