import Desingularization.FunctorialResolution.ValuativeIdealBounds.NonZeroDivisorsAndSpans
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealBounds

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

lemma norm_pow_eq {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact hahnNorm_one
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

lemma norm_le_pow_of_pow_dvd {κ : Type u} [Field κ] {t z : HahnRing κ} {n : ℕ} (h : t ^ n ∣ z) : hahnNorm z ≤ hahnNorm t ^ n := by
  obtain ⟨c, rfl⟩ := h
  rw [hahnNorm_mul, norm_pow_eq]
  exact mul_le_of_le_one_right (pow_nonneg (hahnNorm_nonneg _) _) (hahnNorm_le_one _)

def normBallIdeal {X : Type*} [CommRing X] {κ : Type u} [Field κ] (P₀ : X →+* HahnRing κ) (r : ℝ) (hr : 0 ≤ r) : Ideal X where
  carrier := {f | hahnNorm (P₀ f) ≤ r}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *; exact (hahnNorm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp [hahnNorm_zero, hr]
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, hahnNorm_mul] at *
    exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans hx

lemma pow_le_normBallIdeal {X : Type*} [CommRing X] {κ : Type u} [Field κ] (P₀ : X →+* HahnRing κ) (I : Ideal X) {a : ℝ}
    (ha : 0 ≤ a) (hI : ∀ x ∈ I, hahnNorm (P₀ x) ≤ a) (n : ℕ) : I ^ n ≤ normBallIdeal P₀ (a ^ n) (pow_nonneg ha n) := by
  induction n with
  | zero =>
    intro x _
    show hahnNorm (P₀ x) ≤ a ^ 0
    rw [pow_zero]
    exact hahnNorm_le_one _
  | succ n ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr fun r hr s hs => ?_
    have hr' : hahnNorm (P₀ r) ≤ a ^ n := ih hr
    show hahnNorm (P₀ (r * s)) ≤ a ^ (n + 1)
    rw [map_mul, hahnNorm_mul, pow_succ]
    exact mul_le_mul hr' (hI s hs) (hahnNorm_nonneg _) (pow_nonneg ha n)

private lemma hahnNorm_sum_lt_of_forall {κ : Type u} [Field κ] {ι : Type*} (s : Finset ι) (g : ι → HahnRing κ) {r : ℝ}
    (hr : 0 < r) (h : ∀ i ∈ s, hahnNorm (g i) < r) : hahnNorm (∑ i ∈ s, g i) < r :=
  Finset.sum_induction g (fun x => hahnNorm x < r)
    (fun a b ha hb => (hahnNorm_add_le_max a b).trans_lt (max_lt ha hb))
    (by show hahnNorm (0 : HahnRing κ) < r; rw [hahnNorm_zero]; exact hr) h

lemma norm_le_of_mem_integralClosureIdeal {X : Type*} [CommRing X] {κ : Type u} [Field κ] (P₀ : X →+* HahnRing κ) (I : Ideal X) {a : ℝ}
    (ha : 0 ≤ a) (hI : ∀ x ∈ I, hahnNorm (P₀ x) ≤ a) {f : X} (hf : f ∈ integralClosureOfIdeal I) : hahnNorm (P₀ f) ≤ a := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < hahnNorm (P₀ f) := ha.trans_lt hlt
  simp only [integralClosureOfIdeal, Set.mem_ofPred_eq] at hf
  obtain ⟨n, c, hn, hc, heq⟩ := hf
  have key := congrArg P₀ heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero] at key
  have hcn : ∀ j, hahnNorm (P₀ (c j)) ≤ a ^ j := fun j => pow_le_normBallIdeal P₀ I ha hI j (hc j)
  have hsum : hahnNorm (∑ i ∈ Finset.range n, P₀ (c (n - i)) * P₀ f ^ i) < hahnNorm (P₀ f) ^ n := by
    apply hahnNorm_sum_lt_of_forall _ _ (pow_pos hpos n)
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hahnNorm_mul, norm_pow_eq]
    calc hahnNorm (P₀ (c (n - i))) * hahnNorm (P₀ f) ^ i ≤ a ^ (n - i) * hahnNorm (P₀ f) ^ i :=
          mul_le_mul_of_nonneg_right (hcn _) (pow_nonneg hpos.le _)
      _ < hahnNorm (P₀ f) ^ (n - i) * hahnNorm (P₀ f) ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt ha (Nat.sub_ne_zero_of_lt hin)) (pow_pos hpos _)
      _ = hahnNorm (P₀ f) ^ n := by rw [← pow_add, Nat.sub_add_cancel hin.le]
  have hyn : P₀ f ^ n = -(∑ i ∈ Finset.range n, P₀ (c (n - i)) * P₀ f ^ i) := eq_neg_of_add_eq_zero_left key
  have heqn : hahnNorm (P₀ f) ^ n = hahnNorm (∑ i ∈ Finset.range n, P₀ (c (n - i)) * P₀ f ^ i) := by
    rw [← norm_pow_eq, hyn, hahnNorm_neg]
  rw [← heqn] at hsum
  exact lt_irrefl _ hsum

lemma mem_integralClosureIdeal_of_mem {X : Type*} [CommRing X] (I : Ideal X) {f : X} (hf : f ∈ I) : f ∈ integralClosureOfIdeal I := by
  simp only [integralClosureOfIdeal, Set.mem_ofPred_eq]
  refine ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · subst h
      rw [pow_one]
      exact I.neg_mem hf
    · exact zero_mem _
  · simp

lemma norm_le_sSup_of_mem_span {X : Type*} [CommRing X] {κ : Type u} [Field κ] (P₀ : X →+* HahnRing κ) (s : Set X)
    {f : X} (hf : f ∈ Ideal.span s) : hahnNorm (P₀ f) ≤ sSup ((fun g => hahnNorm (P₀ g)) '' s) := by
  have hbdd : BddAbove ((fun g => hahnNorm (P₀ g)) '' s) :=
    ⟨1, by rintro _ ⟨g, -, rfl⟩; exact hahnNorm_le_one _⟩
  have h0 : 0 ≤ sSup ((fun g => hahnNorm (P₀ g)) '' s) :=
    Real.sSup_nonneg (by rintro _ ⟨g, -, rfl⟩; exact hahnNorm_nonneg _)
  refine Submodule.span_induction (p := fun x _ => hahnNorm (P₀ x) ≤ sSup ((fun g => hahnNorm (P₀ g)) '' s))
    ?_ ?_ ?_ ?_ hf
  · intro x hx
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  · show hahnNorm (P₀ 0) ≤ _
    rw [map_zero, hahnNorm_zero]
    exact h0
  · intro x y _ _ hx hy
    show hahnNorm (P₀ (x + y)) ≤ _
    rw [map_add]
    exact (hahnNorm_add_le_max _ _).trans (max_le hx hy)
  · intro c x _ hx
    show hahnNorm (P₀ (c • x)) ≤ _
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    exact (mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)).trans hx

variable {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K}
  {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

lemma integralClosure_valuativeIdeal_eq (S : JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (X : Subalgebra A K) : integralClosureOfIdeal (boundedValuationIdeal S Ach J d X) = (boundedValuationIdeal S Ach J d X : Set X) := by
  ext f
  constructor
  · intro hf
    show f ∈ boundedValuationIdeal S Ach J d X
    rw [mem_boundedValuationIdeal]
    intro κ _ _ hκ P t P₀ hP hO i₀ y hy
    exact norm_le_of_mem_integralClosureIdeal P₀ _ (pow_nonneg (normOnSet_nonneg _ _) _)
      (fun x hx => mem_boundedValuationIdeal.mp hx κ hκ P t P₀ hP hO i₀ y hy) hf
  · intro hf
    exact mem_integralClosureIdeal_of_mem _ hf

lemma norm_pow_le_sectionNorm {S : JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : IsRepresentation S.ρ} {F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)}
    {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι}
    {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) {κ : Type u} [Field κ] [Algebra k κ] (P : Q.FibrePoint (HahnRing κ))
    (t : HahnRing κ) (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ)
    (hy : ∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) :
    hahnNorm t ^ k₀ ≤ setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} := by
  have hP' := hP
  unfold JetCoverConditions at hP'
  have hmem : S.ambientCoordinate (Sum.inr (Sum.inl ())) ∈ Ach i₀ := hP'.2.2.2.2.1 i₀ _
  have hJ := hP'.2.2.2.2.2.2.1
  have hsp := (hP'.2.2.1 i₀).2
  have hyc : y ⟨_, hmem⟩ = t := (hy _ hmem).trans rfl
  have hbdd : BddAbove ((fun a => hahnNorm (y a)) ''
      {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)}) :=
    ⟨1, by rintro _ ⟨g, -, rfl⟩; exact hahnNorm_le_one _⟩
  have hin : ((⟨_, hmem⟩ : Ach i₀) ^ k₀ : Ach i₀) ∈
      {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} := by
    rw [Set.mem_ofPred_eq]
    unfold Desingularization.FunctorialResolution.EquivariantResolution.globalSections
    rw [SubmonoidClass.coe_pow, Set.mem_ofPred_eq]
    exact ⟨pow_mem hmem k₀, fun R hR => hJ R (hsp hR)⟩
  unfold setNorm
  calc hahnNorm t ^ k₀ = hahnNorm (y ((⟨_, hmem⟩ : Ach i₀) ^ k₀)) := by rw [map_pow, norm_pow_eq, hyc]
    _ ≤ _ := le_csSup hbdd ⟨_, hin, rfl⟩

lemma algebraMap_mem_valuativeIdeal_of_mem_pow {S : JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : IsRepresentation S.ρ} {F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)}
    {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι}
    {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) (X : Subalgebra A K) {s : A} (hs : s ∈ Q.baseIdeal ^ (k₀ * d)) :
    (⟨algebraMap A K s, X.algebraMap_mem s⟩ : X) ∈ boundedValuationIdeal S Ach J d X := by
  rw [mem_boundedValuationIdeal]
  intro κ _ _ hκ P t P₀ hgood hO i₀ y hy
  have hgood' := hgood
  unfold JetSetup.IsGoodPoint at hgood'
  have hpar : P.HasParameter t := hgood'.2.1
  have hA : P₀ ⟨algebraMap A K s, X.algebraMap_mem s⟩ = P.eval (algebraMap A Q.bigradedAlgebra s) := by
    have hO' := hO
    unfold PointLiesOver at hO'
    obtain ⟨ν, xa, xb, ha, hb, hfx, hne⟩ := hO'.2 ⟨algebraMap A K s, X.algebraMap_mem s⟩
    have h1 := hO'.1 _ ν xa xb ha hb hfx hne
    have hfx' : algebraMap A K s * xb = xa := hfx
    have hgen : Q.generator ha = algebraMap A Q.bigradedAlgebra s * Q.generator hb := by
      apply Subtype.ext
      simp only [BigradedData.generator, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, bigradedMonomial,
        AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, hfx']
    rw [hgen, map_mul] at h1
    exact (mul_right_cancel₀ hne h1).symm
  have hbase : ∀ a ∈ Q.baseIdeal, hahnNorm ((P.eval.comp (algebraMap A Q.bigradedAlgebra)) a) ≤ hahnNorm t := by
    intro a ha
    have hd : t ^ 1 ∣ (P.eval.comp (algebraMap A Q.bigradedAlgebra)) a := by
      rw [pow_one]
      exact S.9 (HahnRing κ) P t hpar a ha
    have h2 := norm_le_pow_of_pow_dvd hd
    rw [pow_one] at h2
    exact h2
  have hB : hahnNorm ((P.eval.comp (algebraMap A Q.bigradedAlgebra)) s) ≤ hahnNorm t ^ (k₀ * d) :=
    pow_le_normBallIdeal (P.eval.comp (algebraMap A Q.bigradedAlgebra)) Q.baseIdeal (hahnNorm_nonneg t) hbase (k₀ * d) hs
  rw [hA]
  calc hahnNorm (P.eval (algebraMap A Q.bigradedAlgebra s)) ≤ hahnNorm t ^ (k₀ * d) := hB
    _ = (hahnNorm t ^ k₀) ^ d := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg (hahnNorm_nonneg _) _) (norm_pow_le_sectionNorm hP P t i₀ y hy) d

end

end Desingularization.FunctorialResolution.ValuativeIdealBounds
