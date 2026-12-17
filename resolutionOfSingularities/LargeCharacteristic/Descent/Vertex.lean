import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Descent.LiftOptimal
import LargeCharacteristic.Descent.Localize
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.Descent.VertexProjection
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.LocalInvariant.Multiplicity
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.LocalInvariant.GaugeCentre
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompleteLocal

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

section Ideal

variable {O : Type*} [CommRing O] {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O)
  (N : ℕ) (n : Fin e → ℕ)

def vertexIdeal : Ideal (vertexAlgebra x Y N n) :=
  Ideal.span (Set.range (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪
    {vertexT x Y N n} ∪ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))

theorem vertexAlgebra_isNoetherianRing [IsNoetherianRing O] :
    IsNoetherianRing (vertexAlgebra x Y N n) := by
  classical
  have hfin : Set.Finite ({Laurent.tau 0} ∪
      Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(n j : ℤ)) (Y j)) : Set (Laurent O 1)) :=
    ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
  have hfg : (vertexAlgebra x Y N n).FG := by
    unfold vertexAlgebra
    rw [← hfin.coe_toFinset]
    exact Subalgebra.fg_adjoin_finset _
  have : Algebra.FiniteType O (vertexAlgebra x Y N n) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing O _

private theorem vertexAlgebra_coeff_neg_mem (h : Laurent O 1) (hh : h ∈ vertexAlgebra x Y N n)
    (l : Fin 1 → ℤ) (hl : l 0 < 0) :
    h.coeff l ∈ Ideal.span (Set.range x ∪ Set.range Y) := by
  classical
  set I := Ideal.span (Set.range x ∪ Set.range Y)
  induction hh using Algebra.adjoin_induction generalizing l with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      have hne : Pi.single (0 : Fin 1) (1 : ℤ) ≠ l := by
        intro h'
        have := congrFun h' 0
        simp at this
        omega
      simp [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne]
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · exact I.zero_mem
    · simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      · exact I.zero_mem
  | algebraMap r =>
    have hne : (0 : Fin 1 → ℤ) ≠ l := by
      intro h'
      rw [← h'] at hl
      simp at hl
    simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne]
  | add a b _ _ ha hb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact I.add_mem (ha l hl) (hb l hl)
  | mul a b _ _ ha hb =>
    rw [AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with hm
    · by_cases h₁ : m₁ 0 < 0
      · exact I.mul_mem_right _ (ha m₁ h₁)
      · have h₂ : m₂ 0 < 0 := by
          have := congrFun hm 0
          simp only [Pi.add_apply] at this
          omega
        exact I.mul_mem_left _ (hb m₂ h₂)
    · exact I.zero_mem

private def vertexIdealZero : Ideal (vertexAlgebra x Y N n) :=
  Ideal.span ({vertexT x Y N n} ∪ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))

private theorem vertexIdealZero_le : vertexIdealZero x Y N n ≤ vertexIdeal x Y u N n := by
  apply Ideal.span_mono
  rintro z ((hz | hz) | hz)
  · exact Or.inl (Or.inl (Or.inr hz))
  · exact Or.inl (Or.inr hz)
  · exact Or.inr hz

private theorem vertex_exists_sub_mem (h : vertexAlgebra x Y N n) :
    ∃ c : O, h - algebraMap O _ c ∈ vertexIdealZero x Y N n := by
  obtain ⟨h, hh⟩ := h
  induction hh using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    apply Ideal.subset_span
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
  | algebraMap r =>
    refine ⟨r, ?_⟩
    have : (⟨algebraMap O (Laurent O 1) r, Subalgebra.algebraMap_mem _ r⟩ : vertexAlgebra x Y N n) =
        algebraMap O _ r := rfl
    rw [this, sub_self]
    exact Ideal.zero_mem _
  | add a b ha' hb' ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c + c', ?_⟩
    have e : (⟨a + b, add_mem ha' hb'⟩ : vertexAlgebra x Y N n) - algebraMap O _ (c + c') =
        ((⟨a, ha'⟩ : vertexAlgebra x Y N n) - algebraMap O _ c) + (⟨b, hb'⟩ - algebraMap O _ c') := by
      rw [map_add]
      have : (⟨a + b, add_mem ha' hb'⟩ : vertexAlgebra x Y N n) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
      rw [this]
      ring
    rw [e]
    exact add_mem hc hc'
  | mul a b ha' hb' ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c', hc'⟩ := hb
    refine ⟨c * c', ?_⟩
    have e : (⟨a * b, mul_mem ha' hb'⟩ : vertexAlgebra x Y N n) - algebraMap O _ (c * c') =
        ((⟨a, ha'⟩ : vertexAlgebra x Y N n) - algebraMap O _ c) * ⟨b, hb'⟩ +
          algebraMap O _ c * (⟨b, hb'⟩ - algebraMap O _ c') := by
      rw [map_mul]
      have : (⟨a * b, mul_mem ha' hb'⟩ : vertexAlgebra x Y N n) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
      rw [this]
      ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hc')

private theorem vertex_coeff_nonpos_mem (t : vertexAlgebra x Y N n)
    (ht : t ∈ vertexIdealZero x Y N n) (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    (t : Laurent O 1).coeff l ∈ Ideal.span (Set.range x ∪ Set.range Y) := by
  classical
  set I := Ideal.span (Set.range x ∪ Set.range Y)
  induction ht using Submodule.span_induction generalizing l with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      have hne : Pi.single (0 : Fin 1) (1 : ℤ) ≠ l := by
        intro h'
        have := congrFun h' 0
        simp at this
        omega
      simp [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, hne]
    · simp only [vertexX, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · exact I.zero_mem
    · simp only [vertexY, Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
      · exact I.zero_mem
  | zero => simp
  | add a b _ _ ha hb =>
    rw [AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact I.add_mem (ha l hl) (hb l hl)
  | smul a t _ ht =>
    rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with hm
    · by_cases h₂ : m₂ 0 ≤ 0
      · exact I.mul_mem_left _ (ht m₂ h₂)
      · have h₁ : m₁ 0 < 0 := by
          have := congrFun hm 0
          simp only [Pi.add_apply] at this
          omega
        exact I.mul_mem_right _ (vertexAlgebra_coeff_neg_mem x Y N n a.1 a.2 m₁ h₁)
    · exact I.zero_mem

private theorem vertex_algebraMap_x (i : Fin m) :
    algebraMap O (vertexAlgebra x Y N n) (x i) = vertexX x Y N n i * vertexT x Y N n ^ N := by
  apply Subtype.ext
  change AddMonoidAlgebra.single 0 (x i) =
    AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) * AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ N
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  funext j
  fin_cases j
  simp

private theorem vertex_algebraMap_Y (j : Fin e) :
    algebraMap O (vertexAlgebra x Y N n) (Y j) = vertexY x Y N n j * vertexT x Y N n ^ n j := by
  apply Subtype.ext
  change AddMonoidAlgebra.single 0 (Y j) =
    AddMonoidAlgebra.single (fun _ => -(n j : ℤ)) (Y j) *
      AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ n j
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  congr 1
  funext i
  fin_cases i
  simp

end Ideal

section Local

variable {O : Type*} [CommRing O] [IsLocalRing O] {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O)
  (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

private theorem vertex_map_maximalIdeal_le
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O) :
    (maximalIdeal O).map (algebraMap O (vertexAlgebra x Y N n)) ≤ vertexIdeal x Y u N n := by
  rw [← hm, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨z, hz, rfl⟩
  rcases hz with (⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩
  · rw [vertex_algebraMap_x]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
  · rw [vertex_algebraMap_Y]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))

private theorem vertexIdeal_le_of_homogeneous
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (q₁ : Ideal (vertexAlgebra x Y N n)) [q₁.IsPrime] (hq₁ : IsHomogeneousIdealOf q₁) :
    q₁ ≤ vertexIdeal x Y u N n := by
  intro h hh
  obtain ⟨c, hc⟩ := vertex_exists_sub_mem x Y N n h
  have hI : Ideal.span (Set.range x ∪ Set.range Y) ≤ maximalIdeal O := by
    rw [← hm]
    exact Ideal.span_mono Set.subset_union_left
  have hcomp_eq : Laurent.component (h : Laurent O 1) 0 =
      algebraMap O (Laurent O 1) ((h : Laurent O 1).coeff 0) := rfl
  have hcomp : Laurent.component (h : Laurent O 1) 0 ∈ vertexAlgebra x Y N n := by
    rw [hcomp_eq]
    exact Subalgebra.algebraMap_mem _ _
  have h0 : (h : Laurent O 1).coeff 0 ∈ maximalIdeal O := by
    have hmem := hq₁ h hh 0 hcomp
    by_contra hnot
    have hu : IsUnit ((h : Laurent O 1).coeff 0) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hnot
    have e : (⟨_, hcomp⟩ : vertexAlgebra x Y N n) =
        algebraMap O _ ((h : Laurent O 1).coeff 0) := Subtype.ext hcomp_eq
    rw [e] at hmem
    exact (Ideal.IsPrime.ne_top inferInstance) (Ideal.eq_top_of_isUnit_mem _ hmem (hu.map _))
  have hc0 := vertex_coeff_nonpos_mem x Y N n _ hc 0 le_rfl
  have hcm : c ∈ maximalIdeal O := by
    have e : c = (h : Laurent O 1).coeff 0 -
        ((h - algebraMap O (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) : Laurent O 1).coeff 0 := by
      have : ((algebraMap O (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) : Laurent O 1).coeff 0
          = c := by
        change (AddMonoidAlgebra.single 0 c).coeff 0 = c
        simp [AddMonoidAlgebra.coeff_single]
      rw [AddSubgroupClass.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, this]
      ring
    rw [e]
    exact sub_mem h0 (hI hc0)
  have e : h = algebraMap O _ c + (h - algebraMap O _ c) := by ring
  rw [e]
  exact add_mem (vertex_map_maximalIdeal_le x Y u N n hm (Ideal.mem_map_of_mem _ hcm))
    (vertexIdealZero_le x Y u N n hc)

private theorem vertex_single_coeff_mem (J : Ideal O) (l₀ : Fin 1 → ℤ) (a : O) (ha : a ∈ J)
    (l : Fin 1 → ℤ) : (AddMonoidAlgebra.single l₀ a : Laurent O 1).coeff l ∈ J := by
  classical
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact ha
  · exact J.zero_mem

private theorem vertexT_coeff_nonpos (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    ((vertexT x Y N n : vertexAlgebra x Y N n) : Laurent O 1).coeff l = 0 := by
  have hne : Pi.single (0 : Fin 1) (1 : ℤ) ≠ l := by
    intro h'
    have := congrFun h' 0
    simp at this
    omega
  simp [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single, hne]

private theorem vertex_coeff_nonpos_mem_span (J : Ideal O)
    (hJ : Ideal.span (Set.range x ∪ Set.range Y) ≤ J) (G : Set (vertexAlgebra x Y N n))
    (hG : ∀ g ∈ G, ∀ l : Fin 1 → ℤ, l 0 ≤ 0 → (g : Laurent O 1).coeff l ∈ J)
    (t : vertexAlgebra x Y N n) (ht : t ∈ Ideal.span G) (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    (t : Laurent O 1).coeff l ∈ J := by
  classical
  induction ht using Submodule.span_induction generalizing l with
  | mem g hg => exact hG g hg l hl
  | zero => simp
  | add a b _ _ ha hb =>
    rw [AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact J.add_mem (ha l hl) (hb l hl)
  | smul a t _ ht =>
    rw [smul_eq_mul, Subalgebra.coe_mul, AddMonoidAlgebra.coeff_mul]
    refine Ideal.sum_mem _ fun m₁ _ => Ideal.sum_mem _ fun m₂ _ => ?_
    dsimp only
    split_ifs with hm
    · by_cases h₂ : m₂ 0 ≤ 0
      · exact J.mul_mem_left _ (ht m₂ h₂)
      · have h₁ : m₁ 0 < 0 := by
          have := congrFun hm 0
          simp only [Pi.add_apply] at this
          omega
        exact J.mul_mem_right _ (hJ (vertexAlgebra_coeff_neg_mem x Y N n a.1 a.2 m₁ h₁))
    · exact J.zero_mem

private theorem vertexIdeal_coeff_nonpos_mem
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (t : vertexAlgebra x Y N n) (ht : t ∈ vertexIdeal x Y u N n) (l : Fin 1 → ℤ) (hl : l 0 ≤ 0) :
    (t : Laurent O 1).coeff l ∈ maximalIdeal O := by
  have hI : Ideal.span (Set.range x ∪ Set.range Y) ≤ maximalIdeal O := by
    rw [← hm]
    exact Ideal.span_mono Set.subset_union_left
  have hx : ∀ i, x i ∈ maximalIdeal O := fun i => hI (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  have hY : ∀ j, Y j ∈ maximalIdeal O := fun j => hI (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  have hu : ∀ i, u i ∈ maximalIdeal O := fun i => by
    rw [← hm]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  refine vertex_coeff_nonpos_mem_span x Y N n _ hI _ ?_ t ht l hl
  rintro g (((⟨i, rfl⟩ | hg) | ⟨i, rfl⟩) | ⟨j, rfl⟩) l hl
  · exact vertex_single_coeff_mem _ 0 _ (hu i) l
  · rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [vertexT_coeff_nonpos x Y N n l hl]
    exact Ideal.zero_mem _
  · exact vertex_single_coeff_mem _ _ _ (hx i) l
  · exact vertex_single_coeff_mem _ _ _ (hY j) l

private theorem vertex_algebraMap_coeff_zero (c : O) :
    ((algebraMap O (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) : Laurent O 1).coeff 0 = c := by
  change (AddMonoidAlgebra.single 0 c : Laurent O 1).coeff 0 = c
  simp [AddMonoidAlgebra.coeff_single]

private theorem vertex_mem_of_coeff_zero_mem
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (h : vertexAlgebra x Y N n) (h0 : (h : Laurent O 1).coeff 0 ∈ maximalIdeal O) :
    h ∈ vertexIdeal x Y u N n := by
  obtain ⟨c, hc⟩ := vertex_exists_sub_mem x Y N n h
  have hI : Ideal.span (Set.range x ∪ Set.range Y) ≤ maximalIdeal O := by
    rw [← hm]
    exact Ideal.span_mono Set.subset_union_left
  have hc0 := vertex_coeff_nonpos_mem x Y N n _ hc 0 le_rfl
  have hcm : c ∈ maximalIdeal O := by
    have e : c = (h : Laurent O 1).coeff 0 -
        ((h - algebraMap O (vertexAlgebra x Y N n) c : vertexAlgebra x Y N n) :
          Laurent O 1).coeff 0 := by
      rw [AddSubgroupClass.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        vertex_algebraMap_coeff_zero]
      ring
    rw [e]
    exact sub_mem h0 (hI hc0)
  have e : h = algebraMap O _ c + (h - algebraMap O _ c) := by ring
  rw [e]
  exact add_mem (vertex_map_maximalIdeal_le x Y u N n hm (Ideal.mem_map_of_mem _ hcm))
    (vertexIdealZero_le x Y u N n hc)

private theorem vertexIdeal_isMaximal
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O) :
    (vertexIdeal x Y u N n).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J h hoJ hh hJ => ?_⟩
  · have h10 := vertexIdeal_coeff_nonpos_mem x Y u N n hm 1 h1 0 le_rfl
    have e : ((1 : vertexAlgebra x Y N n) : Laurent O 1).coeff 0 = 1 := by
      have := vertex_algebraMap_coeff_zero x Y N n (1 : O)
      rwa [map_one] at this
    rw [e] at h10
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h10)
  · have hc : (h : Laurent O 1).coeff 0 ∉ maximalIdeal O := fun h0 =>
      hh (vertex_mem_of_coeff_zero_mem x Y u N n hm h h0)
    have hu : IsUnit ((h : Laurent O 1).coeff 0) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hc
    have hd : h - algebraMap O _ ((h : Laurent O 1).coeff 0) ∈ vertexIdeal x Y u N n := by
      apply vertex_mem_of_coeff_zero_mem x Y u N n hm
      rw [AddSubgroupClass.coe_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
        vertex_algebraMap_coeff_zero, sub_self]
      exact Ideal.zero_mem _
    have hcJ : algebraMap O (vertexAlgebra x Y N n) ((h : Laurent O 1).coeff 0) ∈ J := by
      have := J.sub_mem hJ (hoJ hd)
      rwa [sub_sub_cancel] at this
    exact (Ideal.eq_top_iff_one _).1 (Ideal.eq_top_of_isUnit_mem _ hcJ (hu.map _))

private def vertexContract (P : Ideal O) : Ideal (vertexAlgebra x Y N n) :=
  RingHom.ker ((AddMonoidAlgebra.mapRingHom (Fin 1 → ℤ) (Ideal.Quotient.mk P)).comp
    (vertexAlgebra x Y N n).val.toRingHom)

private theorem mem_vertexContract (P : Ideal O) (h : vertexAlgebra x Y N n) :
    h ∈ vertexContract x Y N n P ↔ ∀ l, (h : Laurent O 1).coeff l ∈ P := by
  rw [vertexContract, RingHom.mem_ker, RingHom.comp_apply]
  constructor
  · intro h0 l
    have := congrArg (fun z : Laurent (O ⧸ P) 1 => z.coeff l) h0
    simpa [Ideal.Quotient.eq_zero_iff_mem] using this
  · intro hl
    apply AddMonoidAlgebra.ext
    ext l
    simpa [Ideal.Quotient.eq_zero_iff_mem] using hl l

private theorem vertexContract_isPrime [IsDomain O] (P : Ideal O) [P.IsPrime] :
    (vertexContract x Y N n P).IsPrime :=
  RingHom.ker_isPrime _

private theorem vertexIdeal_height_ge [IsNoetherianRing O] [IsDomain O]
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (hdim : ringKrullDim O = ((e + f : ℕ) : WithBot ℕ∞)) :
    ((e + f : ℕ) : ℕ∞) + 1 ≤ (vertexIdeal x Y u N n).height := by
  have hmax := vertexIdeal_isMaximal x Y u N n hm
  let φ : PrimeSpectrum O → PrimeSpectrum (vertexAlgebra x Y N n) := fun P =>
    ⟨vertexContract x Y N n P.asIdeal, by
      have := P.isPrime
      exact vertexContract_isPrime x Y N n P.asIdeal⟩
  have hφ : StrictMono φ := by
    intro P P' hPP'
    have hlt : P.asIdeal < P'.asIdeal := hPP'
    obtain ⟨c, hc', hc⟩ := SetLike.exists_of_lt hlt
    show vertexContract x Y N n P.asIdeal < vertexContract x Y N n P'.asIdeal
    refine lt_of_le_of_ne (fun h hh => (mem_vertexContract x Y N n _ h).2 fun l =>
      hlt.le ((mem_vertexContract x Y N n _ h).1 hh l)) fun heq => hc ?_
    have hmem : algebraMap O (vertexAlgebra x Y N n) c ∈ vertexContract x Y N n P'.asIdeal := by
      refine (mem_vertexContract x Y N n _ _).2 fun l => ?_
      change (AddMonoidAlgebra.single 0 c : Laurent O 1).coeff l ∈ _
      exact vertex_single_coeff_mem _ 0 c hc' l
    rw [← heq, mem_vertexContract] at hmem
    have := hmem 0
    rwa [vertex_algebraMap_coeff_zero] at this
  let Pm : PrimeSpectrum O := ⟨maximalIdeal O, inferInstance⟩
  have h1 := Order.height_le_height_apply_of_strictMono φ hφ Pm
  have hmh : Order.height Pm = ((e + f : ℕ) : ℕ∞) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
    rw [hdim] at this
    exact_mod_cast this
  have hlt : vertexContract x Y N n (maximalIdeal O) < vertexIdeal x Y u N n := by
    refine lt_of_le_of_ne (fun h hh => vertex_mem_of_coeff_zero_mem x Y u N n hm h
      ((mem_vertexContract x Y N n _ h).1 hh 0)) fun heq => ?_
    have hT : vertexT x Y N n ∈ vertexIdeal x Y u N n :=
      Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
    rw [← heq, mem_vertexContract] at hT
    have := hT (Pi.single 0 1)
    simp [vertexT, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single] at this
  have := vertexContract_isPrime x Y N n (maximalIdeal O)
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h3 : (vertexContract x Y N n (maximalIdeal O)).height = Order.height (φ Pm) :=
    PrimeSpectrum.height_eq_orderHeight (φ Pm)
  calc ((e + f : ℕ) : ℕ∞) + 1 = Order.height Pm + 1 := by rw [hmh]
    _ ≤ Order.height (φ Pm) + 1 := by gcongr
    _ = (vertexContract x Y N n (maximalIdeal O)).height + 1 := by rw [h3]
    _ ≤ _ := h2

private theorem vertex_sum_single (s : Finset ℕ) (D : Fin 1 → ℤ) (a : ℕ → O) :
    ∑ l ∈ s, (AddMonoidAlgebra.single D (a l) : Laurent O 1) =
      AddMonoidAlgebra.single D (∑ l ∈ s, a l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.single_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, ih, AddMonoidAlgebra.single_add]

private theorem vertex_weighted_mem (hN : 0 < N) (l : ℕ) (hl : 1 ≤ l) (c : O)
    (hc : c ∈ weightedMonomialIdeal Y (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) l) :
    ∃ z ∈ Ideal.span (Set.range (vertexY x Y N n)),
      (z : Laurent O 1) = AddMonoidAlgebra.single (fun _ => -((N * l : ℕ) : ℤ)) c := by
  classical
  induction hc using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨b, hb, rfl⟩ := hg
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : ∑ j, (b j : ℝ) * ((((n j : ℚ) / N : ℚ)) : ℝ) = ((∑ j, b j * n j : ℕ) : ℝ) / N := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hs : N * l ≤ ∑ j, b j * n j := by
      have h1 := hb
      rw [h2, le_div_iff₀ hNr] at h1
      have : ((N * l : ℕ) : ℝ) ≤ ((∑ j, b j * n j : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
      exact_mod_cast this
    have hb0 : ∃ j₀, b j₀ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : ∑ j, (b j : ℝ) * ((((n j : ℚ) / N : ℚ)) : ℝ) = 0 := by simp [hcon]
      have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith [hb]
    obtain ⟨j₀, hj₀⟩ := hb0
    refine ⟨(∏ j, vertexY x Y N n j ^ b j) * vertexT x Y N n ^ (∑ j, b j * n j - N * l), ?_, ?_⟩
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j₀)) _
          (Nat.pos_of_ne_zero hj₀)))
    · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd]
      have hY : ∀ j, ((vertexY x Y N n j ^ b j : vertexAlgebra x Y N n) : Laurent O 1) =
          AddMonoidAlgebra.single (b j • fun _ => -(n j : ℤ)) (Y j ^ b j) := by
        intro j
        rw [Subalgebra.coe_pow]
        change AddMonoidAlgebra.single (fun _ => -(n j : ℤ)) (Y j) ^ b j = _
        rw [AddMonoidAlgebra.single_pow]
      simp_rw [hY]
      rw [AddMonoidAlgebra.prod_single]
      change _ * AddMonoidAlgebra.single (Pi.single 0 1) 1 ^ _ = _
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
      congr 1
      funext i
      fin_cases i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply]
      simp only [Fin.isValue, Pi.single_eq_same, mul_one, nsmul_eq_mul]
      push_cast
      rw [Nat.cast_sub hs]
      push_cast
      simp only [Pi.single_eq_same, mul_one, mul_neg, Finset.sum_neg_distrib]
      ring
  | zero => exact ⟨0, Ideal.zero_mem _, by simp [AddMonoidAlgebra.single_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz, hzc⟩ := ha
    obtain ⟨z', hz', hzc'⟩ := hb
    exact ⟨z + z', add_mem hz hz', by rw [AddMemClass.coe_add, hzc, hzc', AddMonoidAlgebra.single_add]⟩
  | smul r a _ ha =>
    obtain ⟨z, hz, hzc⟩ := ha
    refine ⟨algebraMap O _ r * z, Ideal.mul_mem_left _ _ hz, ?_⟩
    rw [Subalgebra.coe_mul, hzc, smul_eq_mul]
    change AddMonoidAlgebra.single 0 r * _ = _
    rw [AddMonoidAlgebra.single_mul_single, zero_add]

private theorem vertexX_pow_mem (hN : 0 < N) (μ : ℕ) (i : Fin m) (c : ℕ → O)
    (hc : ∀ l, 1 ≤ l → l ≤ μ →
      c l ∈ weightedMonomialIdeal Y (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) l)
    (hrel : x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0) :
    vertexX x Y N n i ^ μ ∈ Ideal.span (Set.range (vertexY x Y N n)) := by
  classical
  have hK : ∀ l, ∃ z : vertexAlgebra x Y N n, 1 ≤ l → l ≤ μ →
      z ∈ Ideal.span (Set.range (vertexY x Y N n)) ∧
        (z : Laurent O 1) = AddMonoidAlgebra.single (fun _ => -((N * l : ℕ) : ℤ)) (c l) := by
    intro l
    by_cases h : 1 ≤ l ∧ l ≤ μ
    · obtain ⟨z, hz, hzc⟩ := vertex_weighted_mem x Y N n hN l h.1 (c l) (hc l h.1 h.2)
      exact ⟨z, fun _ _ => ⟨hz, hzc⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose z hz using hK
  set D : Fin 1 → ℤ := fun _ => -((N * μ : ℕ) : ℤ) with hD
  have e : vertexX x Y N n i ^ μ + ∑ l ∈ Finset.Icc 1 μ, z l * vertexX x Y N n i ^ (μ - l) = 0 := by
    apply Subtype.ext
    have h1 : ((vertexX x Y N n i ^ μ : vertexAlgebra x Y N n) : Laurent O 1) =
        AddMonoidAlgebra.single D (x i ^ μ) := by
      rw [Subalgebra.coe_pow]
      change AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) ^ μ = _
      rw [AddMonoidAlgebra.single_pow]
      congr 1
      funext j
      simp only [Pi.smul_apply, hD]
      push_cast
      ring
    have h2 : ∀ l ∈ Finset.Icc 1 μ,
        ((z l * vertexX x Y N n i ^ (μ - l) : vertexAlgebra x Y N n) : Laurent O 1) =
          AddMonoidAlgebra.single D (c l * x i ^ (μ - l)) := by
      intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.1 hl
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, (hz l hl1 hl2).2]
      change AddMonoidAlgebra.single _ (c l) *
        AddMonoidAlgebra.single (fun _ => -(N : ℤ)) (x i) ^ (μ - l) = _
      rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
      congr 1
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, hD]
      rw [nsmul_eq_mul, Nat.cast_sub hl2]
      push_cast
      ring
    rw [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl h2,
      vertex_sum_single, h1, ← AddMonoidAlgebra.single_add, hrel, AddMonoidAlgebra.single_zero]
    rfl
  rw [eq_neg_of_add_eq_zero_left e]
  exact neg_mem (Ideal.sum_mem _ fun l hl =>
    Ideal.mul_mem_right _ _ (hz l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2).1)

private theorem vertexIdeal_height_le [IsNoetherianRing O] (hN : 0 < N) {μ : ℕ}
    (hm : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (hrel : ∀ i, ∃ c : ℕ → O, (∀ l, 1 ≤ l → l ≤ μ →
      c l ∈ weightedMonomialIdeal Y (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) l) ∧
        x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0) :
    (vertexIdeal x Y u N n).height ≤ ((e + f : ℕ) : ℕ∞) + 1 := by
  classical
  have := vertexAlgebra_isNoetherianRing x Y N n
  have hmax := vertexIdeal_isMaximal x Y u N n hm
  set s : Finset (vertexAlgebra x Y N n) :=
    Finset.univ.image (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪
      {vertexT x Y N n} ∪ Finset.univ.image (vertexY x Y N n) with hs
  set J : Ideal (vertexAlgebra x Y N n) := Ideal.span (s : Set (vertexAlgebra x Y N n)) with hJ
  have hsJ : ∀ z ∈ s, z ∈ J := fun z hz => Ideal.subset_span hz
  have hYJ : Ideal.span (Set.range (vertexY x Y N n)) ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hsJ _ (by simp [hs])
  have hJo : J ≤ vertexIdeal x Y u N n := by
    rw [hJ, Ideal.span_le]
    intro z hz
    simp only [hs, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hz
    rcases hz with (⟨i, rfl⟩ | rfl) | ⟨j, rfl⟩
    · exact Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
    · exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hmin : vertexIdeal x Y u N n ∈ J.minimalPrimes := by
    refine ⟨⟨hmax.isPrime, hJo⟩, fun q hq hqo => ?_⟩
    obtain ⟨hqp, hJq⟩ := hq
    rw [vertexIdeal, Ideal.span_le]
    rintro z (((⟨i, rfl⟩ | hz) | ⟨i, rfl⟩) | ⟨j, rfl⟩)
    · exact hJq (hsJ _ (by simp [hs]))
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hJq (hsJ _ (by simp [hs]))
    · obtain ⟨c, hc, hc'⟩ := hrel i
      exact hqp.mem_of_pow_mem μ (hJq (hYJ (vertexX_pow_mem x Y N n hN μ i c hc hc')))
    · exact hJq (hYJ (Ideal.subset_span ⟨j, rfl⟩))
  have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes J _ hmin
  have h2 : J.spanRank.toENat ≤ (s.card : ℕ∞) := by
    rw [Submodule.spanRank_toENat_eq_iInf_finset_card]
    exact iInf_le_of_le ⟨s, rfl⟩ le_rfl
  have h3 : s.card ≤ e + f + 1 := by
    have a1 := Finset.card_union_le (Finset.univ.image
      (fun i => algebraMap O (vertexAlgebra x Y N n) (u i)) ∪ {vertexT x Y N n})
      (Finset.univ.image (vertexY x Y N n))
    have a2 := Finset.card_union_le (Finset.univ.image
      (fun i => algebraMap O (vertexAlgebra x Y N n) (u i))) {vertexT x Y N n}
    have a3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin f)))
      (f := fun i => algebraMap O (vertexAlgebra x Y N n) (u i))
    have a4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin e))) (f := vertexY x Y N n)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at a1 a2 a3 a4
    rw [hs]
    omega
  calc (vertexIdeal x Y u N n).height ≤ (s.card : ℕ∞) := h1.trans h2
    _ ≤ ((e + f : ℕ) : ℕ∞) + 1 := by exact_mod_cast h3

end Local

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]
  {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

theorem vertexIdeal_isPrime_and_eftLocal (g : Gauge (d + 2)) (hO : EFTLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N) :
    ∃ _ : (vertexIdeal x Y u N n).IsPrime,
      EFTLocal k d (Localization.AtPrime (vertexIdeal x Y u N n)) ∧
        ringKrullDim (Localization.AtPrime (vertexIdeal x Y u N n)) = ringKrullDim O + 1 := by
  have hm := hL.2.1
  have hdimO := hL.2.2.2.1
  have := hO.isDomain
  have hmax := vertexIdeal_isMaximal x Y u N n hm
  have hprime := hmax.isPrime
  refine ⟨hprime, ?_⟩
  have hheight : (vertexIdeal x Y u N n).height = ((e + f : ℕ) : ℕ∞) + 1 :=
    le_antisymm (vertexIdeal_height_le x Y u N n hN hm hL.2.2.2.2.2.2)
      (vertexIdeal_height_ge x Y u N n hm hdimO)
  have hdimE : ringKrullDim (Localization.AtPrime (vertexIdeal x Y u N n)) = ringKrullDim O + 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (vertexIdeal x Y u N n)
      (Localization.AtPrime (vertexIdeal x Y u N n)), hheight, hdimO]
    norm_cast
  have := hO.essFiniteType
  have hft : Algebra.FiniteType O (vertexAlgebra x Y N n) := by
    classical
    have hfin : Set.Finite ({Laurent.tau 0} ∪
        Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
        Set.range (fun j => Laurent.monomial (fun _ => -(n j : ℤ)) (Y j)) : Set (Laurent O 1)) :=
      ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
    have hfg : (vertexAlgebra x Y N n).FG := by
      unfold vertexAlgebra
      rw [← hfin.coe_toFinset]
      exact Subalgebra.fg_adjoin_finset _
    exact (Subalgebra.fg_iff_finiteType _).mp hfg
  have : Algebra.EssFiniteType k (vertexAlgebra x Y N n) :=
    Algebra.EssFiniteType.comp k O (vertexAlgebra x Y N n)
  refine ⟨⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩, hdimE⟩
  · rw [hdimE]
    have h1 : ringKrullDim O + 1 ≤ (d : WithBot ℕ∞) + 1 := by gcongr
    exact h1.trans (le_of_eq (by norm_cast))
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨algebraMap O _ s, fun p hp => ?_⟩
    rw [Polynomial.aeval_algebraMap_apply]
    exact (hs p hp).map _

private def vertexEps (κ : Type*) [Field κ] (e f : ℕ) :
    MvPowerSeries (Option (Fin e ⊕ Fin f)) κ →ₐ[κ] MvPowerSeries (Fin e ⊕ Fin f) κ where
  toRingHom := weightedReesEps κ (Fin e) (Fin f)
  commutes' c := by
    change weightedReesEps κ (Fin e) (Fin f) (algebraMap κ _ c) = algebraMap κ _ c
    rw [weightedReesEps, RingHom.comp_apply]
    change PowerSeries.constantCoeff
      ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ) (algebraMap κ _ c)) = _
    rw [AlgEquiv.commutes]
    rfl

private theorem vertexEps_toRingHom (κ : Type*) [Field κ] (e f : ℕ) :
    (vertexEps κ e f).toRingHom = weightedReesEps κ (Fin e) (Fin f) := rfl

private theorem vertexEps_surjective (κ : Type*) [Field κ] (e f : ℕ) :
    Function.Surjective (vertexEps κ e f) := by
  intro h
  refine ⟨(MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).symm (PowerSeries.C h), ?_⟩
  change weightedReesEps κ (Fin e) (Fin f) _ = h
  rw [weightedReesEps, RingHom.comp_apply]
  change PowerSeries.constantCoeff ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ)
    ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).symm (PowerSeries.C h))) = h
  rw [AlgEquiv.apply_symm_apply, PowerSeries.constantCoeff_C]

private theorem vertexEps_ker (κ : Type*) [Field κ] (e f : ℕ) :
    RingHom.ker (vertexEps κ e f).toRingHom = Ideal.span {MvPowerSeries.X none} := by
  ext w
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, vertexEps_toRingHom, weightedReesEps,
    RingHom.comp_apply]
  change PowerSeries.constantCoeff ((MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ) w) = 0 ↔ _
  rw [← PowerSeries.X_dvd_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨(MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).symm q, ?_⟩
    apply (MvPowerSeries.optionEquivLeft (Fin e ⊕ Fin f) κ).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, MvPowerSeries.optionEquivLeft_X_none]
    exact hq
  · rintro ⟨q, rfl⟩
    rw [map_mul, MvPowerSeries.optionEquivLeft_X_none]
    exact dvd_mul_right _ _

private theorem vertex_linearPart_X_none (κ : Type*) [Field κ] (e f : ℕ) :
    linearPart (MvPowerSeries.X none : MvPowerSeries (Option (Fin e ⊕ Fin f)) κ) ≠ 0 := by
  classical
  rw [linearPart_X]
  intro h
  have := congrFun h none
  simp at this

theorem vertex_io_eq (g : Gauge (d + 2)) (hg : g.Good p) (hO : EFTLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hμ : 1 < mu O) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    [(vertexIdeal x Y u N n).IsPrime] [IsNoetherianRing (vertexAlgebra x Y N n)] :
    io g (Localization.AtPrime (vertexIdeal x Y u N n)) = io g O ∧
      centre g (Localization.AtPrime (vertexIdeal x Y u N n)) =
        (Ideal.span (Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))).map
          (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime (vertexIdeal x Y u N n))) := by
  classical
  obtain ⟨_, hEFT, -⟩ := vertexIdeal_isPrime_and_eftLocal x Y u N n g hO hdim hN hL
  have hD : IsClassDD (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) :=
    isClassDD_completion p hEFT
  have : CharP (Localization.AtPrime (vertexIdeal x Y u N n)) p :=
    charP_of_injective_ringHom (algebraMap k (Localization.AtPrime (vertexIdeal x Y u N n))).injective p
  have : CharP (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) p :=
    charP_of_injective_ringHom ((algebraMap (Localization.AtPrime (vertexIdeal x Y u N n))
      (Completion (Localization.AtPrime (vertexIdeal x Y u N n)))).comp
        (algebraMap k (Localization.AtPrime (vertexIdeal x Y u N n)))).injective p
  have : CharP (ResidueField (Completion (Localization.AtPrime (vertexIdeal x Y u N n)))) p :=
    charP_of_injective_ringHom ((residue (Completion (Localization.AtPrime (vertexIdeal x Y u N n)))).comp
      ((algebraMap (Localization.AtPrime (vertexIdeal x Y u N n))
        (Completion (Localization.AtPrime (vertexIdeal x Y u N n)))).comp
          (algebraMap k (Localization.AtPrime (vertexIdeal x Y u N n))))).injective p
  have hdimN : ringKrullDim (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) <
      ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim (Localization.AtPrime (vertexIdeal x Y u N n)) p]
    exact lt_of_le_of_lt hEFT.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))
  have hef : e + f ≤ d := by
    have h1 : ((e + f : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := hL.2.2.2.1 ▸ hdim
    exact_mod_cast h1
  have hσ : Fintype.card (Fin e ⊕ Fin f) ≤ d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hσ₁ : Fintype.card (Fin e ⊕ Fin f) + 1 ≤ d + 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hσ' : Fintype.card (Option (Fin e ⊕ Fin f)) ≤ d + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨φ, F, F₀, hproj, -, hφY, -, hsurj, hchar, hadm, hrank, hopt₀, hinit⟩ :=
    vertex_projection x Y u N n g hg hO hdim hμ hN hL (vertexIdeal x Y u N n) rfl
  have hred := LocalInvariant.isReductionProjection_of_admissible hD hproj hsurj hchar hadm

  have hmu : mu (Localization.AtPrime (vertexIdeal x Y u N n)) = mu O := by
    change ClassDD.mu _ = _
    rw [← ClassDD.projectionRank_eq_mu hD hred, hrank]

  have hψ₀ : ENNReal.ofReal (g.psi (vertexWeightZero (f := f) n N)) = inv g O := by
    obtain ⟨F', σ', -, hw', -, hψ'⟩ := exists_optimal_weightedProjection_of_lift g hg hO x Y u _ hL
    have hcomp : F'.w = vertexWeightZero (f := f) n N ∘ σ' := by
      funext s
      rw [hw' s, Function.comp_apply]
      rcases σ' s with j | t <;> rfl
    rw [← hψ', hcomp, LocalInvariant.psi_comp_equiv]
  have hψ : g.psi (vertexWeight (f := f) n N) = g.psi (vertexWeightZero (f := f) n N) :=
    MonicSystem.transport_psi_option_zero g hσ₁ _
  have hinvF : ClassDD.inv (Completion (Localization.AtPrime (vertexIdeal x Y u N n))) g =
      F.inv g := ClassDD.inv_eq_inv hD g hg hdimN hred hsurj hchar
  have hle : F.inv g ≤ inv g O := by
    refine (F.inv_le g hadm).trans (le_of_eq ?_)
    change ENNReal.ofReal (g.psi (vertexWeight (f := f) n N)) = _
    rw [hψ, hψ₀]
  have hge : inv g O ≤ F.inv g := by
    have h1 := F.inv_map_hyperplane_le g hg hσ' (vertexEps _ e f) (vertexEps_surjective _ e f)
      (MvPowerSeries.X none) (vertexEps_ker _ e f) (vertex_linearPart_X_none _ e f)
      (by simp [Fintype.card_option])
    rw [vertexEps_toRingHom, hinit, F₀.inv_initialSystem g hg hσ _ _ hopt₀, ← hopt₀.2] at h1
    change ENNReal.ofReal (g.psi (vertexWeightZero (f := f) n N)) ≤ _ at h1
    rw [hψ₀] at h1
    exact h1
  have hinv : inv g (Localization.AtPrime (vertexIdeal x Y u N n)) = inv g O := by
    change ClassDD.inv _ g = _
    rw [hinvF]
    exact le_antisymm hle hge
  refine ⟨?_, ?_⟩
  · change ioValue (mu _) (inv g _) = ioValue (mu O) (inv g O)
    rw [hmu, hinv]

  have hoptF : F.IsOptimal g 0 (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)) := by
    refine ⟨hadm, ?_⟩
    change ENNReal.ofReal (g.psi (vertexWeight (f := f) n N)) = _
    rw [hψ, hψ₀]
    exact (le_antisymm hle hge).symm
  have hP := ClassDD.pStar_eq hD g hg hdimN hred hsurj hchar hoptF
  have hpos : ∀ j, (0 : ℝ) < (((n j : ℚ) / N : ℚ) : ℝ) := fun j => by
    exact_mod_cast (hL.1 j).1
  have hplus : (Centre.standard (vertexWeight (f := f) n N) (vertexWeight_nonneg n N)).plusIdeal.map φ =
      Ideal.span (Set.range fun j => vertexMap (vertexIdeal x Y u N n) (vertexY x Y N n j)) := by
    rw [Centre.plusIdeal, Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rcases s with _ | (j | t)
      · exact absurd hs (by simp [Centre.plusIndices, Centre.standard, vertexWeight])
      · exact ⟨j, (hφY j).symm⟩
      · exact absurd hs (by simp [Centre.plusIndices, Centre.standard, vertexWeight, vertexWeightZero])
    · rintro ⟨j, rfl⟩
      refine ⟨MvPowerSeries.X (some (Sum.inl j)), ⟨some (Sum.inl j), ?_, rfl⟩, hφY j⟩
      change 0 < vertexWeight (f := f) n N (some (Sum.inl j))
      exact hpos j
  have hx0 : (Set.range fun i => vertexMap (vertexIdeal x Y u N n) (vertexX x Y N n i) -
      φ ((0 : Fin m → MvPowerSeries (Option (Fin e ⊕ Fin f))
        (ResidueField (Completion (Localization.AtPrime (vertexIdeal x Y u N n))))) i)) =
      Set.range fun i => vertexMap (vertexIdeal x Y u N n) (vertexX x Y N n i) := by
    simp
  rw [hx0, hplus, ← Ideal.span_union] at hP
  have hJ : Ideal.span ((Set.range fun i => vertexMap (vertexIdeal x Y u N n) (vertexX x Y N n i)) ∪
      Set.range fun j => vertexMap (vertexIdeal x Y u N n) (vertexY x Y N n j)) =
      ((Ideal.span (Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n))).map
        (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime (vertexIdeal x Y u N n)))).map
          (algebraMap (Localization.AtPrime (vertexIdeal x Y u N n))
            (Completion (Localization.AtPrime (vertexIdeal x Y u N n)))) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  rw [hJ] at hP
  change (ClassDD.pStar _ g).comap _ = _
  rw [hP]
  have := hD.isNoetherianRing
  exact flatLocal_comap_map_eq _

theorem le_vertexIdeal (g : Gauge (d + 2)) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    (q₁ : Ideal (vertexAlgebra x Y N n)) [q₁.IsPrime] (hq₁ : IsHomogeneousIdealOf q₁)
    (hT : vertexT x Y N n ∈ q₁)
    (hm : (maximalIdeal O).map (algebraMap O (vertexAlgebra x Y N n)) ≤ q₁) :
    q₁ ≤ vertexIdeal x Y u N n := by
  exact vertexIdeal_le_of_homogeneous x Y u N n hL.2.1 q₁ hq₁

theorem vertex_io_lt (g : Gauge (d + 2)) (hg : g.Good p) (hO : EFTLocal k d O)
    (hdim : ringKrullDim O ≤ (d : WithBot ℕ∞)) (hμ : 1 < mu O) (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N)
    [(vertexIdeal x Y u N n).IsPrime] [IsNoetherianRing (vertexAlgebra x Y N n)]
    (hdesc : DescentAt g (Localization.AtPrime (vertexIdeal x Y u N n)))
    (q₁ : Ideal (vertexAlgebra x Y N n)) [q₁.IsPrime] (hq₁ : q₁ ≤ vertexIdeal x Y u N n)
    (hxy : ¬ ((∀ i, vertexX x Y N n i ∈ q₁) ∧ ∀ j, vertexY x Y N n j ∈ q₁)) :
    io g O < io g (Localization.AtPrime q₁) := by
  obtain ⟨hio, hcen⟩ := vertex_io_eq x Y u N n g hg hO hdim hμ hN hL
  obtain ⟨hle, hiff⟩ := io_atPrime_le_of_le g q₁ (vertexIdeal x Y u N n) hq₁ hdesc
  rw [← hio]
  refine lt_of_le_of_ne hle fun heq => hxy ?_
  have hc := hiff.mp heq.symm
  rw [hcen] at hc
  have hdisj : Disjoint ((vertexIdeal x Y u N n).primeCompl : Set (vertexAlgebra x Y N n))
      (q₁ : Set (vertexAlgebra x Y N n)) := by
    rw [Set.disjoint_left]
    intro a ha haq
    exact ha (hq₁ haq)
  have hcomap : (q₁.map (algebraMap (vertexAlgebra x Y N n)
      (Localization.AtPrime (vertexIdeal x Y u N n)))).comap
      (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime (vertexIdeal x Y u N n))) = q₁ :=
    IsLocalization.under_map_of_isPrime_disjoint (vertexIdeal x Y u N n).primeCompl _
      inferInstance hdisj
  have hmem : ∀ z ∈ Set.range (vertexX x Y N n) ∪ Set.range (vertexY x Y N n), z ∈ q₁ := by
    intro z hz
    rw [← hcomap, Ideal.mem_comap]
    exact hc (Ideal.mem_map_of_mem _ (Ideal.subset_span hz))
  exact ⟨fun i => hmem _ (Or.inl ⟨i, rfl⟩), fun j => hmem _ (Or.inr ⟨j, rfl⟩)⟩

end Descent

end LargeCharacteristic

end
