import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u v

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma algebraMap_mem_degree_zero (a : A) : algebraMap A K a ∈ Q.piece 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Q.one_mem_piece

def antidiagonalPairs (ν : ℕ × ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (ν.1 + 1) ×ˢ Finset.range (ν.2 + 1)) ×ˢ (Finset.range (ν.1 + 1) ×ˢ Finset.range (ν.2 + 1))).filter
    (fun p => p.1 + p.2 = ν)

lemma mem_antidiagonalPairs {ν : ℕ × ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} : p ∈ antidiagonalPairs ν ↔ p.1 + p.2 = ν := by
  unfold antidiagonalPairs
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  subst h
  simp only [Finset.mem_product, Finset.mem_range, Prod.fst_add, Prod.snd_add]
  omega

lemma coeff_mem_of_mem_bigraded {s : AddMonoidAlgebra K (ℕ × ℕ)} (hs : s ∈ Q.bigradedAlgebra) :
    ∀ ν, s.coeff ν ∈ Q.piece ν := by
  refine Algebra.adjoin_induction (p := fun s _ => ∀ ν, s.coeff ν ∈ Q.piece ν) ?_ ?_ ?_ ?_ hs
  · rintro f ⟨μ, y, hy, rfl⟩ ν
    rw [bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  · intro a ν
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ algebraMap_mem_degree_zero Q a
    · exact zero_mem _
  · intro x y _ _ hx hy ν
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx ν) (hy ν)
  · intro x y _ _ hx hy ν
    rw [AddMonoidAlgebra.coeff_mul_antidiag x y ν (antidiagonalPairs ν) mem_antidiagonalPairs]
    refine Submodule.sum_mem _ fun p hp => ?_
    rw [← mem_antidiagonalPairs.1 hp]
    exact Q.mul_mem_piece _ _ _ _ (hx p.1) (hy p.2)

lemma coe_homogeneousElement {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    ((Q.generator hx : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = AddMonoidAlgebra.single ν x := rfl

lemma algebraMap_bigraded_eq_homogeneousElement (a : A) : algebraMap A Q.bigradedAlgebra a = Q.generator (algebraMap_mem_degree_zero Q a) := by
  apply Subtype.ext
  rw [coe_homogeneousElement, Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
  rfl

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {L : Type v} [CommRing L] {D : Subring L} {ψ : K →+* L} {κ : Type u} [Field κ]
  {η : D →+* HahnRing κ} {N : ℕ × ℕ → HahnRing κ} {hmem : ∀ ν x, x ∈ Q.piece ν → ψ x ∈ D}

variable (hdiv : ∀ ν x (hx : x ∈ Q.piece ν), N ν ∣ η ⟨ψ x, hmem ν x hx⟩)

open Classical in
def weightQuotient (ν : ℕ × ℕ) (x : K) : HahnRing κ :=
  if hx : x ∈ Q.piece ν then Classical.choose (hdiv ν x hx) else 0

include hdiv in
lemma weightQuotient_spec {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : η ⟨ψ x, hmem ν x hx⟩ = N ν * weightQuotient hdiv ν x := by
  unfold weightQuotient
  rw [dif_pos hx]
  exact Classical.choose_spec (hdiv ν x hx)

variable (hN : ∀ ν, N ν ≠ 0)

include hN in
lemma weightQuotient_eq {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) {c : HahnRing κ} (h : N ν * c = η ⟨ψ x, hmem ν x hx⟩) :
    weightQuotient hdiv ν x = c := by
  apply mul_left_cancel₀ (hN ν)
  rw [← weightQuotient_spec hdiv hx, h]

include hN in
lemma weightQuotient_zero (ν : ℕ × ℕ) : weightQuotient hdiv ν 0 = 0 := by
  refine weightQuotient_eq hdiv hN (zero_mem _) ?_
  have e : ∀ h, (⟨ψ 0, h⟩ : D) = 0 := fun h => Subtype.ext (by simp)
  rw [mul_zero, e, map_zero]

include hN in
lemma weightQuotient_add {ν : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν) :
    weightQuotient hdiv ν (x + y) = weightQuotient hdiv ν x + weightQuotient hdiv ν y := by
  refine weightQuotient_eq hdiv hN (add_mem hx hy) ?_
  have e : ∀ h, (⟨ψ (x + y), h⟩ : D) = ⟨ψ x, hmem ν x hx⟩ + ⟨ψ y, hmem ν y hy⟩ :=
    fun h => Subtype.ext (by simp)
  rw [e, map_add, mul_add, ← weightQuotient_spec hdiv hx, ← weightQuotient_spec hdiv hy]

include hN in
lemma weightQuotient_sum {ν : ℕ × ℕ} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ Q.piece ν) :
    weightQuotient hdiv ν (∑ i ∈ s, f i) = ∑ i ∈ s, weightQuotient hdiv ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact weightQuotient_zero hdiv hN ν
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ∈ Q.piece ν := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      weightQuotient_add hdiv hN (hf i (Finset.mem_insert_self i s)) (Submodule.sum_mem _ hs), ih hs]

variable (hadd : ∀ ν ν', N (ν + ν') = N ν * N ν')

include hN hadd in
lemma weightQuotient_mul {a b ν : ℕ × ℕ} (hab : a + b = ν) {x y : K} (hx : x ∈ Q.piece a) (hy : y ∈ Q.piece b) :
    weightQuotient hdiv ν (x * y) = weightQuotient hdiv a x * weightQuotient hdiv b y := by
  subst hab
  refine weightQuotient_eq hdiv hN (Q.mul_mem_piece a b x y hx hy) ?_
  have e : ∀ h, (⟨ψ (x * y), h⟩ : D) = ⟨ψ x, hmem a x hx⟩ * ⟨ψ y, hmem b y hy⟩ :=
    fun h => Subtype.ext (by simp)
  rw [e, map_mul, weightQuotient_spec hdiv hx, weightQuotient_spec hdiv hy, hadd]
  ring

def weightQuotientSeries (s : Q.bigradedAlgebra) : AddMonoidAlgebra (HahnRing κ) (ℕ × ℕ) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support
    (fun ν => weightQuotient hdiv ν ((s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν)) (by
      intro ν hne
      rw [Finsupp.mem_support_iff]
      intro h0; apply hne; rw [h0]; exact weightQuotient_zero hdiv hN ν))

lemma coeff_weightQuotientSeries (s : Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    (weightQuotientSeries hdiv hN s).coeff ν = weightQuotient hdiv ν ((s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν) := rfl

variable (h0 : N 0 = 1)

include hadd h0 in
def weightQuotientHom : Q.bigradedAlgebra →+* AddMonoidAlgebra (HahnRing κ) (ℕ × ℕ) where
  toFun := weightQuotientSeries hdiv hN
  map_one' := by
    classical
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [coeff_weightQuotientSeries, OneMemClass.coe_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      refine weightQuotient_eq hdiv hN Q.one_mem_piece ?_
      rw [h0, mul_one]
      have : (⟨ψ 1, hmem 0 1 Q.one_mem_piece⟩ : D) = 1 := Subtype.ext (by simp)
      rw [this, map_one]
    · exact weightQuotient_zero hdiv hN ν
  map_mul' s t := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    have hs := coeff_mem_of_mem_bigraded Q s.2
    have ht := coeff_mem_of_mem_bigraded Q t.2
    rw [coeff_weightQuotientSeries, MulMemClass.coe_mul,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ ν (antidiagonalPairs ν) mem_antidiagonalPairs,
      AddMonoidAlgebra.coeff_mul_antidiag _ _ ν (antidiagonalPairs ν) mem_antidiagonalPairs,
      weightQuotient_sum hdiv hN]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [coeff_weightQuotientSeries, coeff_weightQuotientSeries]
      exact weightQuotient_mul hdiv hN hadd (mem_antidiagonalPairs.1 hp) (hs p.1) (ht p.2)
    · intro p hp
      rw [← mem_antidiagonalPairs.1 hp]
      exact Q.mul_mem_piece _ _ _ _ (hs p.1) (ht p.2)
  map_zero' := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [coeff_weightQuotientSeries, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, weightQuotient_zero hdiv hN]
    rfl
  map_add' s t := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
    rw [coeff_weightQuotientSeries, AddMemClass.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      weightQuotient_add hdiv hN (coeff_mem_of_mem_bigraded Q s.2 ν) (coeff_mem_of_mem_bigraded Q t.2 ν)]
    rfl

def augmentation : AddMonoidAlgebra (HahnRing κ) (ℕ × ℕ) →+* HahnRing κ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id (HahnRing κ)) (1 : Multiplicative (ℕ × ℕ) →* HahnRing κ)
    (fun _ _ => Commute.one_right _)

def evaluationOfWeights : Q.bigradedAlgebra →+* HahnRing κ := augmentation.comp (weightQuotientHom hdiv hN hadd h0)

lemma evaluationOfWeights_homogeneousElement {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : evaluationOfWeights hdiv hN hadd h0 (Q.generator hx) = weightQuotient hdiv ν x := by
  have hs : weightQuotientSeries hdiv hN (Q.generator hx) = AddMonoidAlgebra.single ν (weightQuotient hdiv ν x) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun μ => ?_)
    rw [coeff_weightQuotientSeries, coe_homogeneousElement, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · exact weightQuotient_zero hdiv hN μ
  show augmentation (weightQuotientSeries hdiv hN (Q.generator hx)) = _
  rw [hs]
  show AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single ν _) = _
  rw [AddMonoidAlgebra.liftNC_single]
  simp

lemma evaluationOfWeights_homogeneousElement_mul {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    evaluationOfWeights hdiv hN hadd h0 (Q.generator hx) * N ν = η ⟨ψ x, hmem ν x hx⟩ := by
  rw [evaluationOfWeights_homogeneousElement, mul_comm]
  exact (weightQuotient_spec hdiv hx).symm

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
  {L : Type v} [CommRing L] (D : Subring L) (ψ : K →+* L) {κ : Type u} [Field κ]
  (η : D →+* HahnRing κ) (N : ℕ × ℕ → HahnRing κ)

theorem exists_formalPoint_of_weights (hN : ∀ ν, N ν ≠ 0) (h0 : N 0 = 1) (hadd : ∀ ν ν', N (ν + ν') = N ν * N ν')
    (hmem : ∀ ν x, x ∈ Q.piece ν → ψ x ∈ D)
    (hdiv : ∀ ν x (hx : x ∈ Q.piece ν), N ν ∣ η ⟨ψ x, hmem ν x hx⟩)
    (hgood : ∃ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
      (u₁ u₂ : (HahnRing κ)ˣ), η ⟨ψ m₁, hmem _ _ h₁⟩ = u₁ * N (n + 1, 0) ∧ η ⟨ψ m₂, hmem _ _ h₂⟩ = u₂ * N (0, n' + 1)) :
    ∃ P : Q.FibrePoint (HahnRing κ), ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨ψ x, hmem ν x hx⟩ := by
  obtain ⟨n, n', m₁, m₂, h₁, h₂, u₁, u₂, e₁, e₂⟩ := hgood
  have k₁ : evaluationOfWeights hdiv hN hadd h0 (Q.generator h₁) = u₁ :=
    mul_right_cancel₀ (hN _) (by rw [evaluationOfWeights_homogeneousElement_mul, e₁])
  have k₂ : evaluationOfWeights hdiv hN hadd h0 (Q.generator h₂) = u₂ :=
    mul_right_cancel₀ (hN _) (by rw [evaluationOfWeights_homogeneousElement_mul, e₂])
  refine ⟨⟨evaluationOfWeights hdiv hN hadd h0, n, n', m₁, m₂, h₁, h₂, ?_⟩,
    fun ν x hx => evaluationOfWeights_homogeneousElement_mul hdiv hN hadd h0 hx⟩
  rw [k₁, k₂]
  exact u₁.isUnit.mul u₂.isUnit

theorem parameter_of_weights (hN : ∀ ν, N ν ≠ 0) (hmem : ∀ ν x, x ∈ Q.piece ν → ψ x ∈ D) (P : Q.FibrePoint (HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨ψ x, hmem ν x hx⟩) (t : HahnRing κ)
    (ht : ∀ n n', N (n, n' + 1) = t * N (n + 1, n')) : P.HasParameter t := by
  intro n n' x hx
  apply mul_right_cancel₀ (hN (n + 1, n'))
  rw [hP _ x (Q.piece_step n n' hx), mul_comm t, mul_assoc, ← ht, hP _ x hx]

theorem formalPoint_algebraMap_base_field {k : Type*} [Field k] [Algebra k A] [Algebra k κ] (h0 : N 0 = 1)
    (hmem : ∀ ν x, x ∈ Q.piece ν → ψ x ∈ D) (P : Q.FibrePoint (HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨ψ x, hmem ν x hx⟩)
    (hk : ∀ c : k, η ⟨ψ (algebraMap A K (algebraMap k A c)), hmem 0 _ (algebraMap_mem_degree_zero Q _)⟩ =
      algebraMap k (HahnRing κ) c) :
    ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c := by
  intro c
  have e := hP 0 _ (algebraMap_mem_degree_zero Q (algebraMap k A c))
  rw [h0, mul_one, hk c] at e
  rw [algebraMap_bigraded_eq_homogeneousElement]
  exact e

theorem goodPoint_of_parameter {k : Type u} [Field k] [Algebra k A] {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) [Algebra k κ] (P : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ)
    (hk : ∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) (hT : P.HasParameter t)
    (ht0 : 0 < hahnNorm t) (ht1 : hahnNorm t < 1) : S.IsGoodPoint P t := by
  unfold JetTubes.JetSetup.IsGoodPoint
  refine ⟨hk, hT, ?_, ht0, ht1⟩
  unfold JetTubes.JetSetup.sectionAt
  exact (S.isUnit_jetLift_f.map (algebraMap A Q.bigradedAlgebra)).map P.eval

theorem goodPoint_of_weights {k : Type u} [Field k] [Algebra k A] {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    (S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) [Algebra k κ] (hN : ∀ ν, N ν ≠ 0) (h0 : N 0 = 1)
    (hmem : ∀ ν x, x ∈ Q.piece ν → ψ x ∈ D) (P : Q.FibrePoint (HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨ψ x, hmem ν x hx⟩) (t : HahnRing κ)
    (ht : ∀ n n', N (n, n' + 1) = t * N (n + 1, n'))
    (hk : ∀ c : k, η ⟨ψ (algebraMap A K (algebraMap k A c)), hmem 0 _ (algebraMap_mem_degree_zero Q _)⟩ =
      algebraMap k (HahnRing κ) c)
    (ht0 : 0 < hahnNorm t) (ht1 : hahnNorm t < 1) : S.IsGoodPoint P t := by
  exact goodPoint_of_parameter _ S P t (formalPoint_algebraMap_base_field _ _ _ _ _ h0 hmem P hP hk)
    (parameter_of_weights _ _ _ _ _ hN hmem P hP t ht) ht0 ht1

theorem formalPointOver_of_weights (hN : ∀ ν, N ν ≠ 0) (hmem : ∀ ν x, x ∈ Q.piece ν → ψ x ∈ D) (P : Q.FibrePoint (HahnRing κ))
    (hP : ∀ ν x (hx : x ∈ Q.piece ν), P.eval (Q.generator hx) * N ν = η ⟨ψ x, hmem ν x hx⟩)
    (X : Subalgebra A K) (hX : ∀ f ∈ X, ψ f ∈ D)
    (hrep : ∀ f : X, ∃ (ν : ℕ × ℕ) (xa xb : K) (ha : xa ∈ Q.piece ν) (hb : xb ∈ Q.piece ν),
      (f : K) * xb = xa ∧ η ⟨ψ xb, hmem ν xb hb⟩ ≠ 0) :
    PointLiesOver P (η.comp ((ψ.comp X.val.toRingHom).codRestrict D (fun f => hX f.1 f.2))) := by
  unfold PointLiesOver
  constructor
  · intro f ν xa xb ha hb hf _
    subst hf
    apply mul_right_cancel₀ (hN ν)
    rw [hP ν _ ha, mul_assoc, hP ν _ hb, RingHom.comp_apply, ← map_mul]
    exact congrArg η (Subtype.ext (by simp))
  · intro f
    obtain ⟨ν, xa, xb, ha, hb, hf, hne⟩ := hrep f
    refine ⟨ν, xa, xb, ha, hb, hf, fun h => hne ?_⟩
    rw [← hP ν xb hb, h, zero_mul]

end

end

end Desingularization.FunctorialResolution.SmoothPairIndependence
