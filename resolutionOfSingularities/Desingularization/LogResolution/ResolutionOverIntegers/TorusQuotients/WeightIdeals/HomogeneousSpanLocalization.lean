import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LocalizationKrullDimension
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

theorem mem_spanIn_iff {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Subalgebra k K} {S : Set K}
    (hS : S ⊆ A) (y : A) : (y : K) ∈ spanIn A S ↔ y ∈ Ideal.span {x : A | (x : K) ∈ S} := by
  have himg : (Algebra.linearMap A K) '' {x : A | (x : K) ∈ S} = S := by
    ext z; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz; exact ⟨⟨z, hS hz⟩, hz, rfl⟩
  have e : Submodule.span A S =
      Submodule.map (Algebra.linearMap A K) (Submodule.span A {x : A | (x : K) ∈ S}) := by
    rw [← Submodule.span_image, himg]
  unfold spanIn
  rw [SetLike.mem_coe, e]
  constructor
  · rintro ⟨y', hy', he⟩
    have : y' = y := Subtype.ext he
    rw [← this]; exact hy'
  · intro hy; exact ⟨y, hy, rfl⟩

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] {T : K''} {E : Subalgebra k K''} [GradedRing (weightSubmodule (K' := K') T E)]

theorem eq_decompose_of_sum_eq (ht : Transcendental K' T) (x : E) (ψ : ℤ → K'') (s : Finset ℤ)
    (hψ : ∀ m, HasWeight (K' := K') T m (ψ m)) (hsum : (x : K'') = ∑ m ∈ s, ψ m) :
    ∀ m ∈ s, ψ m = (decompose (weightSubmodule (K' := K') T E) x m : K'') := by
  classical
  let s' := s ∪ (decompose (weightSubmodule (K' := K') T E) x).support
  let h : ℤ → K'' := fun m => (if m ∈ s then ψ m else 0) - (decompose (weightSubmodule (K' := K') T E) x m : K'')
  have hw : ∀ m, ∃ G : K', h m = algebraMap K' K'' G * T ^ m := by
    intro m
    obtain ⟨G1, hG1⟩ := hψ m
    obtain ⟨G2, hG2⟩ := (decompose (weightSubmodule (K' := K') T E) x m).2
    refine ⟨(if m ∈ s then G1 else 0) - G2, ?_⟩
    simp only [h]
    rw [show ((decompose (weightSubmodule (K' := K') T E) x m : E) : K'') =
      ((decompose (weightSubmodule (K' := K') T E) x m : (weightSubmodule (K' := K') T E) m) : E) from rfl, hG2]
    split_ifs <;> simp [hG1, sub_mul]
  choose G hG using hw
  have hx : (x : K'') = ∑ m ∈ (decompose (weightSubmodule (K' := K') T E) x).support,
      ((decompose (weightSubmodule (K' := K') T E) x m : E) : K'') := by
    conv_lhs => rw [← sum_support_decompose (weightSubmodule (K' := K') T E) x]
    simp
  have e1 : ∑ m ∈ s', (if m ∈ s then ψ m else 0) = ∑ m ∈ s, ψ m := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.subset_union_left]
  have e2 : ∑ m ∈ s', ((decompose (weightSubmodule (K' := K') T E) x m : E) : K'') =
      ∑ m ∈ (decompose (weightSubmodule (K' := K') T E) x).support,
        ((decompose (weightSubmodule (K' := K') T E) x m : E) : K'') :=
    (Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
      rw [DFinsupp.notMem_support_iff.1 hm]; simp)).symm
  have hsum0 : ∑ m ∈ s', algebraMap K' K'' (G m) * T ^ m = 0 := by
    rw [← Finset.sum_congr rfl fun m _ => hG m]
    simp only [h, Finset.sum_sub_distrib]
    rw [e1, e2, ← hsum, ← hx, sub_self]
  have h0 := eq_zero_of_sum_mul_zpow_eq_zero ht s' G hsum0
  intro m hm
  have := hG m
  rw [h0 m (Finset.mem_union_left _ hm)] at this
  simp only [h, if_pos hm, map_zero, zero_mul, sub_eq_zero] at this
  exact this

variable {mm : Ideal E} (hm : IsGradedMaximal (weightSubmodule (K' := K') T E) mm)
include hm

theorem exists_decompose_not_mem {b : E} (hb : b ∉ mm) :
    ∃ j, (decompose (weightSubmodule (K' := K') T E) b j : E) ∉ mm := by
  by_contra hc
  push_neg at hc
  exact hb ((hm.hom.mem_iff).2 hc)

theorem exists_mul_sub_one_mem_of_not_mem {x : E} {j : ℤ} (hx : x ∈ (weightSubmodule (K' := K') T E) j) (hxm : x ∉ mm) :
    ∃ c : E, c ∈ (weightSubmodule (K' := K') T E) (-j) ∧ x * c ∈ (weightSubmodule (K' := K') T E) 0 ∧ x * c ∉ mm ∧
      x * c - 1 ∈ mm := by
  obtain ⟨c, hc, hcm⟩ := hm.inv j x hx hxm
  refine ⟨c, hc, ?_, ?_, hcm⟩
  · have := SetLike.GradedMul.mul_mem hx hc
    rwa [add_neg_cancel] at this
  · intro h
    apply hm.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : (1 : E) = x * c - (x * c - 1) := by ring
    rw [e]; exact mm.sub_mem h hcm

theorem exists_mul_mem_spanIn_of_mem_spanIn_localizationAt [FaithfulSMul k K''] {S : Set K''} (hSE : S ⊆ E) (hS : ∀ x ∈ S, ∃ l, HasWeight (K' := K') T l x)
    {z : E} {l : ℤ} (hz : z ∈ (weightSubmodule (K' := K') T E) l) (hzs : (z : K'') ∈ spanIn (localizationAt E mm) S) :
    ∃ s : E, s ∈ (weightSubmodule (K' := K') T E) 0 ∧ s ∉ mm ∧ ((s * z : E) : K'') ∈ spanIn E S := by
  have hp := hm.isPrime
  obtain ⟨b, hbE, hbU, hbz⟩ := (NormalAffineChart.mem_spanIn_iff_of_isLocalizationOf (NormalAffineChart.isLocalizationOf_localizationAt hp)).1 hzs
  set b' : E := ⟨b, hbE⟩
  have hb' : b' ∉ mm := fun h => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp b').1 h hbU
  obtain ⟨j, hj⟩ := exists_decompose_not_mem hm hb'
  have hI : (Ideal.span {x : E | (x : K'') ∈ S}).IsHomogeneous (weightSubmodule (K' := K') T E) :=
    Ideal.homogeneous_span (weightSubmodule (K' := K') T E) _ (fun x hx => hS _ hx)
  have hbzI : b' * z ∈ Ideal.span {x : E | (x : K'') ∈ S} := (mem_spanIn_iff hSE (b' * z)).1 hbz
  have hjI : (decompose (weightSubmodule (K' := K') T E) b' j : E) * z ∈ Ideal.span {x : E | (x : K'') ∈ S} := by
    rw [← coe_decompose_mul_add_of_right_mem (weightSubmodule (K' := K') T E) hz]; exact hI (j + l) hbzI
  obtain ⟨c, -, hs0, hsm, -⟩ := exists_mul_sub_one_mem_of_not_mem hm (SetLike.coe_mem (decompose (weightSubmodule (K' := K') T E) b' j)) hj
  refine ⟨_, hs0, hsm, (mem_spanIn_iff hSE _).2 ?_⟩
  rw [mul_comm _ c, mul_assoc]
  exact Ideal.mul_mem_left _ _ hjI

theorem exists_mul_mem_of_hasWeight_mem_localizationAt [FaithfulSMul k K''] (ht : Transcendental K' T) {g : K''} {l : ℤ} (hg : HasWeight (K' := K') T l g)
    (hgR : g ∈ localizationAt E mm) : ∃ s : E, s ∈ (weightSubmodule (K' := K') T E) 0 ∧ s ∉ mm ∧ (s : K'') * g ∈ E := by
  classical
  have hp := hm.isPrime
  have hT0 : T ≠ 0 := ne_zero_of_transcendental ht
  obtain ⟨a, b, hb, hgab⟩ := (mem_localizationAt hp).1 hgR
  have hb0 : (b : K'') ≠ 0 := coe_ne_zero_of_not_mem hb
  have hbg : (a : K'') = b * g := by rw [hgab, mul_div_cancel₀ _ hb0]
  obtain ⟨j, hj⟩ := exists_decompose_not_mem hm hb
  have hjs : j ∈ (decompose (weightSubmodule (K' := K') T E) b).support := by
    rw [DFinsupp.mem_support_iff]
    intro h0; apply hj; rw [h0]; exact mm.zero_mem
  obtain ⟨G, hG⟩ := hg
  have key := eq_decompose_of_sum_eq ht a (fun m => ((decompose (weightSubmodule (K' := K') T E) b (m - l) : E) : K'') * g)
    ((decompose (weightSubmodule (K' := K') T E) b).support.image (· + l)) (fun m => by
      obtain ⟨G1, hG1⟩ := (decompose (weightSubmodule (K' := K') T E) b (m - l)).2
      refine ⟨G1 * G, ?_⟩
      rw [show ((decompose (weightSubmodule (K' := K') T E) b (m - l) : E) : K'') =
        ((decompose (weightSubmodule (K' := K') T E) b (m - l) : (weightSubmodule (K' := K') T E) (m - l)) : E) from rfl,
        hG1, hG, map_mul]
      rw [show m = (m - l) + l by ring, zpow_add₀ hT0]
      simp only [sub_add_cancel]; ring) (by
      rw [Finset.sum_image (fun x _ y _ h => by simpa using h), hbg]
      rw [Finset.sum_congr rfl (fun i _ => by rw [add_sub_cancel_right]), ← Finset.sum_mul]
      congr 1
      conv_lhs => rw [← sum_support_decompose (weightSubmodule (K' := K') T E) b]
      simp) (j + l) (Finset.mem_image_of_mem _ hjs)
  rw [add_sub_cancel_right] at key
  have hjg : ((decompose (weightSubmodule (K' := K') T E) b j : E) : K'') * g ∈ E := by
    rw [key]; exact SetLike.coe_mem _
  obtain ⟨c, -, hs0, hsm, -⟩ := exists_mul_sub_one_mem_of_not_mem hm (SetLike.coe_mem (decompose (weightSubmodule (K' := K') T E) b j)) hj
  refine ⟨_, hs0, hsm, ?_⟩
  have e : (((decompose (weightSubmodule (K' := K') T E) b j : E) * c : E) : K'') * g =
      (c : K'') * (((decompose (weightSubmodule (K' := K') T E) b j : E) : K'') * g) := by
    push_cast; ring
  rw [e]; exact E.mul_mem c.2 hjg

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates
