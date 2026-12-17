import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

def castPair (ν : ℕ × ℕ) : ℤ × ℤ := ((ν.1 : ℤ), (ν.2 : ℤ))

lemma castPair_add (a b : ℕ × ℕ) : castPair (a + b) = castPair a + castPair b := by
  simp [castPair]

lemma castPair_zero : castPair 0 = 0 := by simp [castPair]

lemma castPair_injective : Function.Injective castPair := by
  intro a b h
  simp only [castPair, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma algebraMap_monoidAlgebra_eq_single (a : A) :
    algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a = AddMonoidAlgebra.single 0 (algebraMap A K a) := rfl

lemma coeff_mem_reesGradedPiece {f : AddMonoidAlgebra K (ℕ × ℕ)} (hf : f ∈ Q.bigradedAlgebra) (ν : ℕ × ℕ) : f.coeff ν ∈ Q.piece ν := by
  classical
  induction hf using Algebra.adjoin_induction generalizing ν with
  | mem x hx =>
    obtain ⟨μ, y, hy, rfl⟩ := hx
    simp only [bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hy
    · exact zero_mem _
  | algebraMap a =>
    rw [algebraMap_monoidAlgebra_eq_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a Q.one_mem_piece
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx ν) (hy ν)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ (fun μ _ => Submodule.sum_mem _ (fun μ' _ => ?_))
    split_ifs with h
    · rw [← h]; exact Q.mul_mem_piece _ _ _ _ (hx μ) (hy μ')
    · exact zero_mem _

noncomputable def monomialCoaction : Multiplicative (ℕ × ℕ) →* AddMonoidAlgebra (AddMonoidAlgebra K (ℕ × ℕ)) (ℤ × ℤ) where
  toFun ν := AddMonoidAlgebra.single (castPair ν.toAdd) (AddMonoidAlgebra.single ν.toAdd 1)
  map_one' := by
    simp only [toAdd_one, castPair_zero]; rfl
  map_mul' a b := by
    simp only [toAdd_mul, AddMonoidAlgebra.single_mul_single, castPair_add, mul_one]

noncomputable def monoidAlgebraCoaction : AddMonoidAlgebra K (ℕ × ℕ) →ₐ[K] AddMonoidAlgebra (AddMonoidAlgebra K (ℕ × ℕ)) (ℤ × ℤ) :=
  AddMonoidAlgebra.lift K _ (ℕ × ℕ) (monomialCoaction (K := K))

lemma monoidAlgebraCoaction_single (ν : ℕ × ℕ) (x : K) :
    monoidAlgebraCoaction (AddMonoidAlgebra.single ν x) = AddMonoidAlgebra.single (castPair ν) (AddMonoidAlgebra.single ν x) := by
  rw [monoidAlgebraCoaction, AddMonoidAlgebra.lift_single]
  simp [monomialCoaction, AddMonoidAlgebra.smul_single]

noncomputable def reesCoactionFun (f : Q.bigradedAlgebra) : AddMonoidAlgebra Q.bigradedAlgebra (ℤ × ℤ) :=
  ∑ ν ∈ (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support,
    AddMonoidAlgebra.single (castPair ν) (⟨bigradedMonomial ν ((f : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν),
      Q.bigradedMonomial_mem (coeff_mem_reesGradedPiece Q f.2 ν)⟩ : Q.bigradedAlgebra)

lemma mapRingHom_subtype_injective : Function.Injective (AddMonoidAlgebra.mapRingHom (ℤ × ℤ) Q.bigradedAlgebra.val.toRingHom) := by
  intro x y h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have := congrArg (fun F => F.coeff g) h
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at this
  exact Subtype.ext this

lemma map_reesCoactionFun (f : Q.bigradedAlgebra) :
    AddMonoidAlgebra.mapRingHom (ℤ × ℤ) Q.bigradedAlgebra.val.toRingHom (reesCoactionFun Q f) = monoidAlgebraCoaction (f : AddMonoidAlgebra K (ℕ × ℕ)) := by
  rw [reesCoactionFun, map_sum, monoidAlgebraCoaction, AddMonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, AddMonoidAlgebra.mapRingHom_single]
  refine Finset.sum_congr rfl (fun ν _ => ?_)
  simp [monomialCoaction, AddMonoidAlgebra.smul_single, bigradedMonomial]

end

section

open AddMonoidAlgebra

variable {R : Type u} [CommRing R]

noncomputable def augmentation : AddMonoidAlgebra R (ℤ × ℤ) →+* R :=
  (AddMonoidAlgebra.lift R R (ℤ × ℤ) 1).toRingHom

lemma augmentation_single (g : ℤ × ℤ) (r : R) : augmentation (single g r) = r := by
  simp [augmentation]

lemma augmentation_apply (F : AddMonoidAlgebra R (ℤ × ℤ)) : augmentation F = F.coeff.sum (fun _ c => c) := by
  simp [augmentation, AddMonoidAlgebra.lift_apply]

noncomputable def diagonalMonomialHom : Multiplicative (ℤ × ℤ) →* AddMonoidAlgebra (AddMonoidAlgebra R (ℤ × ℤ)) (ℤ × ℤ) where
  toFun g := single g.toAdd (single g.toAdd 1)
  map_one' := rfl
  map_mul' a b := by simp [single_mul_single]

noncomputable def diagonalCoaction : AddMonoidAlgebra R (ℤ × ℤ) →+* AddMonoidAlgebra (AddMonoidAlgebra R (ℤ × ℤ)) (ℤ × ℤ) :=
  (AddMonoidAlgebra.lift R _ (ℤ × ℤ) (diagonalMonomialHom (R := R))).toRingHom

lemma diagonalCoaction_single (g : ℤ × ℤ) (r : R) : diagonalCoaction (single g r) = single g (single g r) := by
  simp [diagonalCoaction, diagonalMonomialHom, smul_single]

lemma diagonalCoaction_coeff (F : AddMonoidAlgebra R (ℤ × ℤ)) (g : ℤ × ℤ) : (diagonalCoaction F).coeff g = single g (F.coeff g) := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy, single_add]
  | single h r =>
    rw [diagonalCoaction_single]
    simp only [coeff_single, Finsupp.single_apply]
    split_ifs <;> simp_all

structure IsTorusCoaction (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) : Prop where
  augmentation_comp : ∀ x, augmentation (γ x) = x
  coassoc : ∀ x, AddMonoidAlgebra.mapRingHom (ℤ × ℤ) γ (γ x) = diagonalCoaction (γ x)

variable {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}

lemma IsTorusCoaction.apply_coeff (h : IsTorusCoaction γ) (x : R) (g : ℤ × ℤ) :
    γ ((γ x).coeff g) = single g ((γ x).coeff g) := by
  have := congrArg (fun F => F.coeff g) (h.coassoc x)
  simpa [AddMonoidAlgebra.coeff_mapRingHom, diagonalCoaction_coeff] using this

lemma IsTorusCoaction.sum_coeff_eq (h : IsTorusCoaction γ) (x : R) : x = (γ x).coeff.sum (fun _ c => c) := by
  rw [← augmentation_apply, h.augmentation_comp]

lemma coeff_mem_of_mem_map_algebraMap (I : Ideal R) {F : AddMonoidAlgebra R (ℤ × ℤ)}
    (hF : F ∈ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))) (g : ℤ × ℤ) : F.coeff g ∈ I := by
  classical
  rw [Ideal.map] at hF
  induction hF using Submodule.span_induction generalizing g with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    show (single 0 a).coeff g ∈ I
    rw [coeff_single, Finsupp.single_apply]
    split_ifs
    · exact ha
    · exact I.zero_mem
  | zero => simp
  | add x y _ _ hx hy => rw [coeff_add, Finsupp.add_apply]; exact I.add_mem (hx g) (hy g)
  | smul a x _ hx =>
    rw [smul_eq_mul, coeff_mul]
    simp only [Finsupp.sum]
    refine I.sum_mem (fun μ _ => I.sum_mem (fun μ' _ => ?_))
    split_ifs
    · exact I.mul_mem_left _ (hx μ')
    · exact I.zero_mem

lemma coeff_coaction_mem (I : Ideal R)
    (hI : I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))) {x : R} (hx : x ∈ I) (g : ℤ × ℤ) :
    (γ x).coeff g ∈ I :=
  coeff_mem_of_mem_map_algebraMap I (hI (Ideal.mem_map_of_mem γ hx)) g

lemma isUnit_single_of_isUnit (g : ℤ × ℤ) {r : R} (hr : IsUnit r) : IsUnit (single g r : AddMonoidAlgebra R (ℤ × ℤ)) := by
  obtain ⟨v, rfl⟩ := hr
  refine ⟨⟨single g (v : R), single (-g) ((v⁻¹ : Rˣ) : R), ?_, ?_⟩, rfl⟩
  · rw [single_mul_single]; simp [AddMonoidAlgebra.one_def]
  · rw [single_mul_single]; simp [AddMonoidAlgebra.one_def]

end

section

open AddMonoidAlgebra

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

noncomputable def reesCoaction : Q.bigradedAlgebra →+* AddMonoidAlgebra Q.bigradedAlgebra (ℤ × ℤ) where
  toFun := reesCoactionFun Q
  map_one' := mapRingHom_subtype_injective Q (by rw [map_reesCoactionFun, map_one, Subalgebra.coe_one, map_one])
  map_mul' a b := mapRingHom_subtype_injective Q (by rw [map_mul, map_reesCoactionFun, map_reesCoactionFun, map_reesCoactionFun, Subalgebra.coe_mul, map_mul])
  map_zero' := mapRingHom_subtype_injective Q (by rw [map_reesCoactionFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' a b := mapRingHom_subtype_injective Q (by rw [map_add, map_reesCoactionFun, map_reesCoactionFun, map_reesCoactionFun, Subalgebra.coe_add, map_add])

lemma reesCoaction_reesMonomial {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) : reesCoaction Q (Q.generator hx) = single (castPair ν) (Q.generator hx) := by
  apply mapRingHom_subtype_injective Q
  rw [mapRingHom_single]
  exact (map_reesCoactionFun Q _).trans (monoidAlgebraCoaction_single ν x)

lemma reesCoaction_algebraMap (a : A) : reesCoaction Q (algebraMap A Q.bigradedAlgebra a) = single 0 (algebraMap A Q.bigradedAlgebra a) := by
  apply mapRingHom_subtype_injective Q
  rw [mapRingHom_single]
  refine (map_reesCoactionFun Q _).trans ?_
  show monoidAlgebraCoaction (algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a) = _
  rw [algebraMap_monoidAlgebra_eq_single, monoidAlgebraCoaction_single, castPair_zero]
  rfl

lemma reesAlgebra_ringHom_ext {X : Type*} [Semiring X] (φ₁ φ₂ : Q.bigradedAlgebra →+* X)
    (h₁ : ∀ a, φ₁ (algebraMap A Q.bigradedAlgebra a) = φ₂ (algebraMap A Q.bigradedAlgebra a))
    (h₂ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν), φ₁ (Q.generator hx) = φ₂ (Q.generator hx)) : φ₁ = φ₂ := by
  ext ⟨f, hf⟩
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨ν, y, hy, rfl⟩ := hx
    exact h₂ ν y hy
  | algebraMap a => exact h₁ a
  | add x y hx' hy' ihx ihy =>
    have e : (⟨x + y, add_mem hx' hy'⟩ : Q.bigradedAlgebra) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx' hy' ihx ihy =>
    have e : (⟨x * y, mul_mem hx' hy'⟩ : Q.bigradedAlgebra) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]

variable {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))

noncomputable def reesCoactionToChart : Q.bigradedAlgebra →+* AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ) :=
  (AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))).comp (reesCoaction Q)

lemma reesCoactionToChart_reesMonomial {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    reesCoactionToChart Q h₁ h₂ (Q.generator hx) = single (castPair ν) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) := by
  simp [reesCoactionToChart, reesCoaction_reesMonomial, mapRingHom_single]

lemma reesCoactionToChart_algebraMap (a : A) :
    reesCoactionToChart Q h₁ h₂ (algebraMap A Q.bigradedAlgebra a) = single 0 (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra a)) := by
  simp [reesCoactionToChart, reesCoaction_algebraMap, mapRingHom_single]

lemma isUnit_reesCoactionToChart_denominator : IsUnit (reesCoactionToChart Q h₁ h₂ (Q.generator h₁ * Q.generator h₂)) := by
  rw [map_mul, reesCoactionToChart_reesMonomial, reesCoactionToChart_reesMonomial, single_mul_single, ← map_mul]
  exact isUnit_single_of_isUnit _ (IsLocalization.Away.algebraMap_isUnit _)

noncomputable def chartCoaction : Q.Chart h₁ h₂ →+* AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ) :=
  IsLocalization.Away.lift (Q.generator h₁ * Q.generator h₂) (isUnit_reesCoactionToChart_denominator Q h₁ h₂)

lemma chartCoaction_algebraMap_reesAlgebra (f : Q.bigradedAlgebra) : chartCoaction Q h₁ h₂ (algebraMap Q.bigradedAlgebra _ f) = reesCoactionToChart Q h₁ h₂ f :=
  IsLocalization.Away.lift_eq _ _ _

lemma chartCoaction_isTorusCoaction : IsTorusCoaction (chartCoaction Q h₁ h₂) := by
  constructor
  · have e : augmentation.comp (chartCoaction Q h₁ h₂) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
      refine reesAlgebra_ringHom_ext Q _ _ (fun a => ?_) (fun ν x hx => ?_)
      · simp [chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_algebraMap, augmentation_single]
      · simp [chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_reesMonomial, augmentation_single]
    intro x; exact RingHom.congr_fun e x
  · have e : (AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (chartCoaction Q h₁ h₂)).comp (chartCoaction Q h₁ h₂) = diagonalCoaction.comp (chartCoaction Q h₁ h₂) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (Q.generator h₁ * Q.generator h₂))
      refine reesAlgebra_ringHom_ext Q _ _ (fun a => ?_) (fun ν x hx => ?_)
      · simp [chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_algebraMap, mapRingHom_single, diagonalCoaction_single]
      · simp [chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_reesMonomial, mapRingHom_single, diagonalCoaction_single]
    intro x; exact RingHom.congr_fun e x

end

section

open AddMonoidAlgebra

variable {R : Type u} [CommRing R] {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}

lemma coaction_inverse_homogeneous {a b : R} {g : ℤ × ℤ} (ha : γ a = single g a) (hab : a * b = 1) : γ b = single (-g) b := by
  have h1 : γ a * γ b = 1 := by rw [← map_mul, hab, map_one]
  have h2 : single (-g) b * single g a = (1 : AddMonoidAlgebra R (ℤ × ℤ)) := by
    rw [single_mul_single, mul_comm b a, hab]; simp [AddMonoidAlgebra.one_def]
  calc γ b = (single (-g) b * single g a) * γ b := by rw [h2, one_mul]
    _ = single (-g) b * (γ a * γ b) := by rw [ha]; ring
    _ = single (-g) b := by rw [h1, mul_one]

lemma coaction_zpow_homogeneous (U : Rˣ) {g : ℤ × ℤ} (hU : γ U = single g (U : R)) (n : ℤ) :
    γ ((U ^ n : Rˣ) : R) = single (n • g) ((U ^ n : Rˣ) : R) := by
  induction n using Int.induction_on with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, map_mul, ih, hU, single_mul_single, add_smul, one_smul]
  | pred n ih =>
    have hinv : γ ((U⁻¹ : Rˣ) : R) = single (-g) ((U⁻¹ : Rˣ) : R) := coaction_inverse_homogeneous hU (Units.mul_inv U)
    rw [zpow_sub_one, Units.val_mul, map_mul, ih, hinv, single_mul_single, sub_smul, one_smul, sub_eq_add_neg]

lemma map_comap_eq_of_homogeneous (h : IsTorusCoaction γ) (U₁ U₂ : Rˣ) (hU₁ : γ U₁ = single (1, 0) (U₁ : R)) (hU₂ : γ U₂ = single (0, 1) (U₂ : R))
    {R₀ : Type*} [CommRing R₀] (ρ : R₀ →+* R) (hρ : ∀ z, γ z = single 0 z → z ∈ Set.range ρ)
    (I : Ideal R) (hI : I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)))) :
    Ideal.map ρ (Ideal.comap ρ I) = I := by
  refine le_antisymm Ideal.map_comap_le (fun x hx => ?_)
  rw [h.sum_coeff_eq x]
  refine Ideal.sum_mem _ (fun g _ => ?_)
  set xg := (γ x).coeff g with hxg
  have hxI : xg ∈ I := coeff_coaction_mem I hI hx g
  have hh : γ xg = single g xg := h.apply_coeff x g
  set u : Rˣ := U₁ ^ g.1 * U₂ ^ g.2 with hu
  have hγu : γ (u : R) = single g (u : R) := by
    rw [hu, Units.val_mul, map_mul, coaction_zpow_homogeneous U₁ hU₁, coaction_zpow_homogeneous U₂ hU₂, single_mul_single]
    congr 1
    ext <;> simp
  have hγu' : γ ((u⁻¹ : Rˣ) : R) = single (-g) ((u⁻¹ : Rˣ) : R) := coaction_inverse_homogeneous hγu (Units.mul_inv u)
  have h0 : γ (xg * ((u⁻¹ : Rˣ) : R)) = single 0 (xg * ((u⁻¹ : Rˣ) : R)) := by
    rw [map_mul, hh, hγu', single_mul_single, add_neg_cancel]
  obtain ⟨r, hr⟩ := hρ _ h0
  have hrI : r ∈ Ideal.comap ρ I := by
    rw [Ideal.mem_comap, hr]; exact I.mul_mem_right _ hxI
  have : xg = ρ r * u := by rw [hr, mul_assoc, Units.inv_mul, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem ρ hrI)

end

section

open AddMonoidAlgebra

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
variable {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))

lemma reesCoaction_coeff (f : Q.bigradedAlgebra) (μ : ℕ × ℕ) :
    (reesCoaction Q f).coeff (castPair μ) = ⟨bigradedMonomial μ ((f : AddMonoidAlgebra K (ℕ × ℕ)).coeff μ), Q.bigradedMonomial_mem (coeff_mem_reesGradedPiece Q f.2 μ)⟩ := by
  classical
  show (reesCoactionFun Q f).coeff (castPair μ) = _
  rw [reesCoactionFun, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, castPair_injective.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · apply Subtype.ext
    simp [Finsupp.notMem_support_iff.mp h, bigradedMonomial]

lemma reesCoactionToChart_coeff (f : Q.bigradedAlgebra) (μ : ℕ × ℕ) :
    (reesCoactionToChart Q h₁ h₂ f).coeff (castPair μ) = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (coeff_mem_reesGradedPiece Q f.2 μ)) := by
  simp only [reesCoactionToChart, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom, reesCoaction_coeff]
  rfl

lemma exists_eq_of_chartCoaction_degree_zero (z : Q.Chart h₁ h₂) (hz : chartCoaction Q h₁ h₂ z = single 0 z) :
    ∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j := by
  obtain ⟨n, f, hfn⟩ := IsLocalization.Away.surj (Q.generator h₁ * Q.generator h₂) z
  have hs : chartCoaction Q h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) =
      single (castPair (1, 1)) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) := by
    rw [chartCoaction_algebraMap_reesAlgebra, map_mul, reesCoactionToChart_reesMonomial, reesCoactionToChart_reesMonomial, single_mul_single, ← map_mul, ← castPair_add]; rfl
  have e := congrArg (chartCoaction Q h₁ h₂) hfn
  have hnn : (0 : ℤ × ℤ) + n • castPair (1, 1) = castPair (n, n) := by simp [castPair]
  rw [map_mul, map_pow, hs, hz, chartCoaction_algebraMap_reesAlgebra, single_pow, single_mul_single, hnn] at e
  have e2 := congrArg (fun F => F.coeff (castPair (n, n))) e
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at e2
  rw [reesCoactionToChart_coeff] at e2
  refine ⟨n, _, coeff_mem_reesGradedPiece Q f.2 (n, n), ?_⟩
  rw [← e2, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

lemma chartCoaction_firstGenerator : chartCoaction Q h₁ h₂ (algebraMap Q.bigradedAlgebra _ (Q.generator h₁)) = single (1, 0) (algebraMap Q.bigradedAlgebra _ (Q.generator h₁)) := by
  rw [chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_reesMonomial]; rfl

lemma chartCoaction_secondGenerator : chartCoaction Q h₁ h₂ (algebraMap Q.bigradedAlgebra _ (Q.generator h₂)) = single (0, 1) (algebraMap Q.bigradedAlgebra _ (Q.generator h₂)) := by
  rw [chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_reesMonomial]; rfl

lemma isUnit_firstGenerator : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_left this

lemma isUnit_secondGenerator : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_right this

lemma chartCoaction_invSelf : chartCoaction Q h₁ h₂ (IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) =
    single (-(1, 1)) (IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) := by
  refine coaction_inverse_homogeneous ?_ (IsLocalization.Away.mul_invSelf _)
  rw [chartCoaction_algebraMap_reesAlgebra, map_mul, reesCoactionToChart_reesMonomial, reesCoactionToChart_reesMonomial, single_mul_single, ← map_mul]; rfl

lemma chartCoaction_exceptionalGenerator : chartCoaction Q h₁ h₂ (Q.chartParameter h₁ h₂) = single (1, -1) (Q.chartParameter h₁ h₂) := by
  rw [BigradedData.chartParameter, map_mul, chartCoaction_invSelf, chartCoaction_algebraMap_reesAlgebra, map_mul, reesCoactionToChart_reesMonomial, reesCoactionToChart_reesMonomial, single_mul_single, single_mul_single,
    ← map_mul]
  congr 1

lemma map_chartCoaction_span_exceptionalGenerator_le : (Ideal.span {Q.chartParameter h₁ h₂}).map (chartCoaction Q h₁ h₂) ≤
    (Ideal.span {Q.chartParameter h₁ h₂}).map (algebraMap _ (AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ))) := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff, chartCoaction_exceptionalGenerator]
  have : (single (1, -1) (Q.chartParameter h₁ h₂) : AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ)) =
      single (1, -1) 1 * algebraMap _ _ (Q.chartParameter h₁ h₂) := by
    show _ = single (1, -1) 1 * single 0 (Q.chartParameter h₁ h₂)
    simp [single_mul_single]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))

end

section

open AddMonoidAlgebra TensorProduct

variable {P R : Type u} [CommRing P] [CommRing R] [Algebra P R]

noncomputable def gradedDerivationComponent (g : ℤ × ℤ) : R →+ AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P] where
  toFun c := (single g (1 : R) : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] KaehlerDifferential.D P R c
  map_zero' := by simp
  map_add' a b := by simp [TensorProduct.tmul_add]

noncomputable def gradedDerivation : AddMonoidAlgebra R (ℤ × ℤ) →+ AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P] :=
  (Finsupp.liftAddHom (gradedDerivationComponent (P := P))).comp (AddMonoidAlgebra.coeffAddEquiv (R := R) (M := ℤ × ℤ)).toAddMonoidHom

lemma gradedDerivation_single (g : ℤ × ℤ) (c : R) :
    gradedDerivation (P := P) (single g c) = (single g (1 : R) : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] KaehlerDifferential.D P R c := by
  simp [gradedDerivation, gradedDerivationComponent]

lemma single_one_tmul_smul (g : ℤ × ℤ) (x : R) (ω : Ω[R⁄P]) :
    (single g (1 : R) : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] (x • ω) = (single g x : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] ω := by
  rw [← TensorProduct.smul_tmul, smul_single', mul_one]

lemma gradedDerivation_mul (F G : AddMonoidAlgebra R (ℤ × ℤ)) : gradedDerivation (P := P) (F * G) = F • gradedDerivation (P := P) G + G • gradedDerivation (P := P) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_smul, smul_add]; abel
  | single a x =>
    induction G using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, add_smul, smul_add]; abel
    | single b y =>
      rw [single_mul_single, gradedDerivation_single, gradedDerivation_single, gradedDerivation_single, Derivation.leibniz, TensorProduct.tmul_add,
        single_one_tmul_smul, single_one_tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
        single_mul_single, single_mul_single,
        mul_one, mul_one, add_comm b a, add_comm]

lemma gradedDerivation_mul_eq_zero {F G : AddMonoidAlgebra R (ℤ × ℤ)} (hF : gradedDerivation (P := P) F = 0) (hG : gradedDerivation (P := P) G = 0) :
    gradedDerivation (P := P) (F * G) = 0 := by
  rw [gradedDerivation_mul, hF, hG, smul_zero, smul_zero, add_zero]

lemma gradedDerivation_single_algebraMap (g : ℤ × ℤ) (p : P) : gradedDerivation (P := P) (single g (algebraMap P R p)) = 0 := by
  rw [gradedDerivation_single, Derivation.map_algebraMap, TensorProduct.tmul_zero]

variable (γ : R →+* AddMonoidAlgebra R (ℤ × ℤ))

def TwistedDifferentials (_γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)) (P : Type u) [CommRing P] [Algebra P R] : Type u :=
  AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P]

noncomputable instance instAddCommGroupTwistedDifferentials : AddCommGroup (TwistedDifferentials γ P) :=
  inferInstanceAs (AddCommGroup (AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P]))

noncomputable instance instModuleTwistedDifferentials : Module R (TwistedDifferentials γ P) :=
  Module.compHom (AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P]) γ

noncomputable instance instModuleBaseTwistedDifferentials : Module P (TwistedDifferentials γ P) :=
  Module.compHom (AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P]) (γ.comp (algebraMap P R))

def toTwistedDifferentials (n : AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P]) : TwistedDifferentials γ P := n

def ofTwistedDifferentials (n : TwistedDifferentials γ P) : AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P] := n

lemma ofTwistedDifferentials_smul (r : R) (n : TwistedDifferentials γ P) : ofTwistedDifferentials γ (r • n) = γ r • ofTwistedDifferentials γ n := rfl

instance instIsScalarTowerTwistedDifferentials : IsScalarTower P R (TwistedDifferentials γ P) := ⟨fun p r n => by
  show γ (p • r) • ofTwistedDifferentials γ n = γ (algebraMap P R p) • (γ r • ofTwistedDifferentials γ n)
  rw [Algebra.smul_def, map_mul, mul_smul]⟩

variable {γ}

noncomputable def twistedDerivation (hP : ∀ p, gradedDerivation (P := P) (γ (algebraMap P R p)) = 0) : Derivation P R (TwistedDifferentials γ P) :=
  Derivation.mk'
    { toFun := fun x => toTwistedDifferentials γ (gradedDerivation (P := P) (γ x))
      map_add' := fun x y => by simp only [map_add]; rfl
      map_smul' := fun p x => by
        show gradedDerivation (P := P) (γ (p • x)) = γ (algebraMap P R p) • gradedDerivation (P := P) (γ x)
        rw [Algebra.smul_def, map_mul, gradedDerivation_mul, hP, smul_zero, add_zero] }
    (fun x y => by
      show gradedDerivation (P := P) (γ (x * y)) = γ x • gradedDerivation (P := P) (γ y) + γ y • gradedDerivation (P := P) (γ x)
      rw [map_mul, gradedDerivation_mul])

lemma twistedDerivation_apply (hP : ∀ p, gradedDerivation (P := P) (γ (algebraMap P R p)) = 0) (x : R) :
    ofTwistedDifferentials γ (twistedDerivation hP x) = gradedDerivation (P := P) (γ x) := rfl

theorem fittingIdeal_map_coaction_le (h : IsTorusCoaction γ) (hP : ∀ p, gradedDerivation (P := P) (γ (algebraMap P R p)) = 0) (j : ℕ) :
    (Desingularization.FunctorialResolution.FormalTubes.fittingIdeal R (Ω[R⁄P]) j).map γ ≤
      Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (AddMonoidAlgebra R (ℤ × ℤ)) (AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P]) j := by
  classical
  set Φ := (twistedDerivation hP).liftKaehlerDifferential with hΦ
  have hΦD : ∀ x : R, ofTwistedDifferentials γ (Φ (KaehlerDifferential.D P R x)) = gradedDerivation (P := P) (γ x) := fun x => by
    rw [hΦ, Derivation.liftKaehlerDifferential_comp_D]; rfl
  rw [Ideal.map_le_iff_le_comap]
  unfold Desingularization.FunctorialResolution.FormalTubes.fittingIdeal
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  rw [Ideal.span_le]
  rintro x ⟨r, c, hr, rfl⟩
  set m' : Fin n → AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P] := fun i => ofTwistedDifferentials γ (Φ (m i)) with hm'
  have hspan : Submodule.span (AddMonoidAlgebra R (ℤ × ℤ)) (Set.range m') = ⊤ := by
    set S := Submodule.span (AddMonoidAlgebra R (ℤ × ℤ)) (Set.range m') with hS
    have s1 : ∀ ω : Ω[R⁄P], ofTwistedDifferentials γ (Φ ω) ∈ S := by
      intro ω
      have hω : ω ∈ Submodule.span R (Set.range m) := by rw [hm]; trivial
      induction hω using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => rw [map_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
      | smul a y _ hy => rw [map_smul, ofTwistedDifferentials_smul]; exact S.smul_mem _ hy
    have s2 : ∀ x : R, (1 : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] KaehlerDifferential.D P R x ∈ S := by
      intro x
      rw [h.sum_coeff_eq x, Finsupp.sum, map_sum, TensorProduct.tmul_sum]
      refine S.sum_mem (fun g _ => ?_)
      have e : (1 : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] KaehlerDifferential.D P R ((γ x).coeff g) =
          (single (-g) (1 : R) : AddMonoidAlgebra R (ℤ × ℤ)) • ofTwistedDifferentials γ (Φ (KaehlerDifferential.D P R ((γ x).coeff g))) := by
        rw [hΦD, h.apply_coeff, gradedDerivation_single, TensorProduct.smul_tmul', smul_eq_mul, single_mul_single, neg_add_cancel, mul_one]
        rfl
      rw [e]
      exact S.smul_mem _ (s1 _)
    have s3 : ∀ ω : Ω[R⁄P], (1 : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] ω ∈ S := by
      intro ω
      have hω : ω ∈ Submodule.span R (Set.range (KaehlerDifferential.D P R)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨z, rfl⟩ := hy
        exact s2 z
      | zero => rw [TensorProduct.tmul_zero]; exact S.zero_mem
      | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact S.add_mem hy hz
      | smul a y _ hy =>
        have e : (1 : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] (a • y) =
            algebraMap R (AddMonoidAlgebra R (ℤ × ℤ)) a • ((1 : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] y) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, mul_one,
            Algebra.algebraMap_eq_smul_one]
        rw [e]
        exact S.smul_mem _ hy
    refine Submodule.eq_top_iff'.mpr (fun z => ?_)
    induction z using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul b ω =>
      have e : b ⊗ₜ[R] ω = b • ((1 : AddMonoidAlgebra R (ℤ × ℤ)) ⊗ₜ[R] ω) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact S.smul_mem _ (s3 ω)
    | add y z hy hz => exact S.add_mem hy hz
  have hle : Ideal.span {x | ∃ (r : Fin (n - j) → Fin n → AddMonoidAlgebra R (ℤ × ℤ)) (c : Fin (n - j) ↪ Fin n),
      (∀ a, ∑ i, r a i • m' i = 0) ∧ x = (Matrix.of fun a b => r a (c b)).det} ≤
      ⨆ (n : ℕ) (m : Fin n → AddMonoidAlgebra R (ℤ × ℤ) ⊗[R] Ω[R⁄P])
        (_ : Submodule.span (AddMonoidAlgebra R (ℤ × ℤ)) (Set.range m) = ⊤),
        Ideal.span {x | ∃ (r : Fin (n - j) → Fin n → AddMonoidAlgebra R (ℤ × ℤ)) (c : Fin (n - j) ↪ Fin n),
          (∀ a, ∑ i, r a i • m i = 0) ∧ x = (Matrix.of fun a b => r a (c b)).det} :=
    le_iSup_of_le n (le_iSup_of_le m' (le_iSup_of_le hspan le_rfl))
  refine Ideal.mem_comap.mpr (hle (Ideal.subset_span ⟨fun a i => γ (r a i), c, fun a => ?_, ?_⟩))
  · have e := congrArg (fun ω => ofTwistedDifferentials γ (Φ ω)) (hr a)
    simp only [map_sum, map_smul, map_zero] at e
    exact e
  · rw [RingHom.map_det]; rfl

theorem fittingIdeal_map_coaction_le' (h : IsTorusCoaction γ) (hP : ∀ p, gradedDerivation (P := P) (γ (algebraMap P R p)) = 0) (j : ℕ)
    (hfin : Module.Finite R (Ω[R⁄P])) :
    (Desingularization.FunctorialResolution.FormalTubes.fittingIdeal R (Ω[R⁄P]) j).map γ ≤
      (Desingularization.FunctorialResolution.FormalTubes.fittingIdeal R (Ω[R⁄P]) j).map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))) := by
  rw [← Desingularization.FunctorialResolution.FormalTubes.fittingIdeal_baseChange R (AddMonoidAlgebra R (ℤ × ℤ)) (Ω[R⁄P]) j hfin]
  exact fittingIdeal_map_coaction_le h hP j

end

section

open AddMonoidAlgebra Polynomial

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
variable {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (0 + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, 0 + 1))

lemma chartCoaction_algebraMap_base (a : A) : chartCoaction Q h₁ h₂ (algebraMap A (Q.Chart h₁ h₂) a) = single 0 (algebraMap A (Q.Chart h₁ h₂) a) := by
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂), chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_algebraMap]

lemma kaehlerDifferential_chart_finite (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI : Algebra k[X] (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
    Module.Finite (Q.Chart h₁ h₂) (Ω[Q.Chart h₁ h₂⁄k[X]]) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k[X] (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  have h1 : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  have h2 : Algebra.FiniteType Q.bigradedAlgebra (Q.Chart h₁ h₂) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (Q.generator h₁ * Q.generator h₂)) (Q.Chart h₁ h₂)
  have h3 : Algebra.FiniteType A (Q.Chart h₁ h₂) := Algebra.FiniteType.trans h1 h2
  haveI : IsScalarTower k A (Q.Chart h₁ h₂) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h4 : Algebra.FiniteType k (Q.Chart h₁ h₂) := Algebra.FiniteType.trans inferInstance h3
  haveI : IsScalarTower k k[X] (Q.Chart h₁ h₂) :=
    IsScalarTower.of_algebraMap_eq (fun x => (Polynomial.aeval_C (Q.chartParameter h₁ h₂) x).symm)
  haveI : Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] _
  infer_instance

lemma map_chartCoaction_fitting_le (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) (D : ℕ) :
    (chartFittingIdeal k Q h₁ h₂ D).map (chartCoaction Q h₁ h₂) ≤
      (chartFittingIdeal k Q h₁ h₂ D).map (algebraMap _ (AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ))) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k[X] (Q.Chart h₁ h₂) := (Polynomial.aeval (Q.chartParameter h₁ h₂)).toRingHom.toAlgebra
  have hfin := kaehlerDifferential_chart_finite Q h₁ h₂ k hFG
  have hX : gradedDerivation (P := k[X]) (chartCoaction Q h₁ h₂ (algebraMap k[X] (Q.Chart h₁ h₂) X)) = 0 := by
    have e : algebraMap k[X] (Q.Chart h₁ h₂) X = Q.chartParameter h₁ h₂ := Polynomial.aeval_X _
    rw [e, chartCoaction_exceptionalGenerator, ← e, gradedDerivation_single_algebraMap]
  have hP : ∀ p : k[X], gradedDerivation (P := k[X]) (chartCoaction Q h₁ h₂ (algebraMap k[X] (Q.Chart h₁ h₂) p)) = 0 := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have e : algebraMap k[X] (Q.Chart h₁ h₂) (Polynomial.C a) = algebraMap A _ (algebraMap k A a) :=
        Polynomial.aeval_C _ _
      rw [e, chartCoaction_algebraMap_base, ← e, gradedDerivation_single_algebraMap]
    | add p q hp hq => rw [RingHom.map_add, RingHom.map_add, map_add, hp, hq, add_zero]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul]
      exact gradedDerivation_mul_eq_zero ih hX
  exact fittingIdeal_map_coaction_le' (chartCoaction_isTorusCoaction Q h₁ h₂) hP D hfin

lemma map_chartCoaction_exceptional_mul_fitting_le (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG) (D : ℕ) :
    (Ideal.span {Q.chartParameter h₁ h₂} * chartFittingIdeal k Q h₁ h₂ D).map (chartCoaction Q h₁ h₂) ≤
      (Ideal.span {Q.chartParameter h₁ h₂} * chartFittingIdeal k Q h₁ h₂ D).map
        (algebraMap _ (AddMonoidAlgebra (Q.Chart h₁ h₂) (ℤ × ℤ))) := by
  rw [Ideal.map_mul, Ideal.map_mul]
  exact Ideal.mul_mono (map_chartCoaction_span_exceptionalGenerator_le Q h₁ h₂) (map_chartCoaction_fitting_le Q h₁ h₂ k hFG D)

lemma chartCoaction_degreeZero_element {j : ℕ} {x : K} (hx : x ∈ Q.piece (j, j)) :
    chartCoaction Q h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) =
      single 0 (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) := by
  rw [map_mul, map_pow, chartCoaction_invSelf, chartCoaction_algebraMap_reesAlgebra, reesCoactionToChart_reesMonomial, single_pow, single_mul_single]
  congr 1
  ext <;> simp [castPair]

lemma chartCoaction_eq_single_zero_iff {R₀ : Type*} [CommRing R₀] (ρ : R₀ →+* Q.Chart h₁ h₂)
    (hρ : ∀ z : Q.Chart h₁ h₂, (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂) ^ j) ↔
        z ∈ Set.range ρ) (z : Q.Chart h₁ h₂) :
    chartCoaction Q h₁ h₂ z = single 0 z ↔ z ∈ Set.range ρ := by
  refine ⟨fun hz => (hρ z).mp (exists_eq_of_chartCoaction_degree_zero Q h₁ h₂ z hz), fun hz => ?_⟩
  obtain ⟨j, x, hx, rfl⟩ := (hρ z).mpr hz
  exact chartCoaction_degreeZero_element Q h₁ h₂ hx

end

section

open AddMonoidAlgebra Polynomial

def finsuppToIntPair : (Fin 2 →₀ ℕ) →+ ℤ × ℤ where
  toFun e := ((e 0 : ℤ), (e 1 : ℤ))
  map_zero' := by simp
  map_add' a b := by simp

lemma finsuppToIntPair_apply (e : Fin 2 →₀ ℕ) : finsuppToIntPair e = ((e 0 : ℤ), (e 1 : ℤ)) := rfl

lemma finsuppToIntPair_injective : Function.Injective finsuppToIntPair := by
  intro a b h
  simp only [finsuppToIntPair_apply, Prod.mk.injEq, Nat.cast_inj] at h
  ext i; fin_cases i
  · exact h.1
  · exact h.2

lemma exists_finsuppToIntPair_eq {g : ℤ × ℤ} (h1 : 0 ≤ g.1) (h2 : 0 ≤ g.2) : ∃ e, finsuppToIntPair e = g :=
  ⟨Finsupp.equivFunOnFinite.symm ![g.1.toNat, g.2.toNat], by
    simp [finsuppToIntPair_apply, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]⟩

noncomputable def polynomialToLaurent (R : Type u) [CommRing R] : MvPolynomial (Fin 2) R →+* AddMonoidAlgebra R (ℤ × ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom R finsuppToIntPair

lemma polynomialToLaurent_injective (R : Type u) [CommRing R] : Function.Injective (polynomialToLaurent R) :=
  AddMonoidAlgebra.mapDomain_injective finsuppToIntPair_injective

lemma polynomialToLaurent_coeff (R : Type u) [CommRing R] (x : MvPolynomial (Fin 2) R) (m : Fin 2 →₀ ℕ) :
    (polynomialToLaurent R x).coeff (finsuppToIntPair m) = MvPolynomial.coeff m x := by
  show Finsupp.mapDomain finsuppToIntPair (AddMonoidAlgebra.coeff x) (finsuppToIntPair m) = _
  rw [Finsupp.mapDomain_apply_of_injective finsuppToIntPair_injective]

lemma mem_range_polynomialToLaurent (R : Type u) [CommRing R] (x : AddMonoidAlgebra R (ℤ × ℤ))
    (hx : ∀ g ∈ x.coeff.support, 0 ≤ g.1 ∧ 0 ≤ g.2) : x ∈ Set.range (polynomialToLaurent R) :=
  ⟨AddMonoidAlgebra.comapDomain finsuppToIntPair finsuppToIntPair_injective x, AddMonoidAlgebra.mapDomain_comapDomain
    (fun g hg => exists_finsuppToIntPair_eq (hx g hg).1 (hx g hg).2) _⟩

lemma support_single_mul_nonneg {R : Type u} [CommRing R] (h : ℤ × ℤ) (x : AddMonoidAlgebra R (ℤ × ℤ)) (M : ℤ)
    (hx : ∀ g ∈ x.coeff.support, -M ≤ g.1 ∧ -M ≤ g.2) (hh : M ≤ h.1 ∧ M ≤ h.2) :
    ∀ g ∈ (single h (1 : R) * x).coeff.support, 0 ≤ g.1 ∧ 0 ≤ g.2 := by
  intro g hg
  rw [Finsupp.mem_support_iff, coeff_single_mul_apply, one_mul] at hg
  have := hx _ (Finsupp.mem_support_iff.mpr hg)
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at this
  constructor <;> omega

theorem isIntegral_coeff_of_monic_eval {C S : Type u} [CommRing C] [CommRing S] [Algebra C S] (F : AddMonoidAlgebra S (ℤ × ℤ))
    (p : Polynomial (AddMonoidAlgebra C (ℤ × ℤ))) (hp : p.Monic)
    (hF : p.eval₂ (mapRingHom (ℤ × ℤ) (algebraMap C S)) F = 0) (ν : ℤ × ℤ) : IsIntegral C (F.coeff ν) := by
  classical
  set n := p.natDegree with hn
  set s : Finset (ℤ × ℤ) := F.coeff.support ∪ (Finset.range (n + 1)).biUnion (fun i => (p.coeff i).coeff.support)
  set N : ℕ := ∑ g ∈ s, (g.1.natAbs + g.2.natAbs) with hNdef
  have hN : ∀ g ∈ s, -(N : ℤ) ≤ g.1 ∧ -(N : ℤ) ≤ g.2 := by
    intro g hg
    have h0 := Finset.single_le_sum (f := fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs) (fun _ _ => Nat.zero_le _) hg
    have h1 : (g.1.natAbs : ℤ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_right _ _) h0
    have h2 : (g.2.natAbs : ℤ) ≤ N := by exact_mod_cast le_trans (Nat.le_add_left _ _) h0
    rw [Int.natCast_natAbs] at h1 h2
    exact ⟨le_trans (neg_le_neg h1) (neg_abs_le _), le_trans (neg_le_neg h2) (neg_abs_le _)⟩
  set φ := mapRingHom (ℤ × ℤ) (algebraMap C S) with hφ
  set t : AddMonoidAlgebra C (ℤ × ℤ) := single ((N : ℤ), (N : ℤ)) 1 with ht
  set q : Polynomial (AddMonoidAlgebra C (ℤ × ℤ)) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (t ^ (n - i) * p.coeff i) with hqdef
  have hqc : ∀ i, q.coeff i = if i ≤ n then t ^ (n - i) * p.coeff i else 0 := by
    intro i
    rw [hqdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]
  have hqn : q.coeff n = 1 := by
    rw [hqc]; simp only [le_refl, if_true, Nat.sub_self, pow_zero, one_mul]
    exact hp.coeff_natDegree
  have hqm : q.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ hqn
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hqc, if_neg (by exact_mod_cast not_le.mpr hi)]
  have hφt : φ t = single ((N : ℤ), (N : ℤ)) 1 := by rw [ht, hφ, mapRingHom_single, map_one]
  have hqe : q.eval₂ φ (φ t * F) = 0 := by
    rw [hqdef, Polynomial.eval₂_finsetSum]
    have e1 : ∀ i ∈ Finset.range (n + 1), (Polynomial.monomial i (t ^ (n - i) * p.coeff i)).eval₂ φ (φ t * F) =
        φ t ^ n * (φ (p.coeff i) * F ^ i) := by
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Polynomial.eval₂_monomial, map_mul, map_pow, mul_pow]
      calc φ t ^ (n - i) * φ (p.coeff i) * (φ t ^ i * F ^ i) = (φ t ^ (n - i) * φ t ^ i) * (φ (p.coeff i) * F ^ i) := by ring
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hin]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Polynomial.eval₂_eq_sum_range, hF, mul_zero]
  have hq_lift : ∀ i, q.coeff i ∈ Set.range (polynomialToLaurent C) := by
    intro i
    rw [hqc]
    split_ifs with hi
    · rcases lt_or_eq_of_le hi with hi' | hi'
      · apply mem_range_polynomialToLaurent
        have htp : t ^ (n - i) = single ((((n - i) * N : ℕ) : ℤ), (((n - i) * N : ℕ) : ℤ)) 1 := by
          rw [ht, single_pow, one_pow]; congr 1
        rw [htp]
        refine support_single_mul_nonneg _ _ N (fun g hg => hN g ?_) ?_
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hg⟩)
        · have : N ≤ (n - i) * N := Nat.le_mul_of_pos_left N (by omega)
          constructor <;> simp <;> exact_mod_cast this
      · rw [hi', Nat.sub_self, pow_zero, one_mul, hp.coeff_natDegree]
        exact ⟨1, map_one _⟩
    · exact ⟨0, map_zero _⟩
  have hG : φ t * F ∈ Set.range (polynomialToLaurent S) := by
    apply mem_range_polynomialToLaurent
    rw [hφt]
    exact support_single_mul_nonneg _ _ N (fun g hg => hN g (Finset.mem_union_left _ hg)) ⟨le_refl _, le_refl _⟩
  obtain ⟨q', hq'map, -, hq'm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts q).mpr hq_lift) hqm
  obtain ⟨G', hG'⟩ := hG
  have hcomm : (polynomialToLaurent S).comp (mapRingHom (Fin 2 →₀ ℕ) (algebraMap C S)) = φ.comp (polynomialToLaurent C) := by
    rw [hφ, polynomialToLaurent, polynomialToLaurent, mapRingHom_comp_mapDomainRingHom]
  have hG'e : q'.eval₂ (mapRingHom (Fin 2 →₀ ℕ) (algebraMap C S)) G' = 0 := by
    apply polynomialToLaurent_injective S
    rw [Polynomial.hom_eval₂, hcomm, ← Polynomial.eval₂_map, hq'map, hG', map_zero, hqe]
  have hint : letI := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := C) (S := S)
      IsIntegral (MvPolynomial (Fin 2) C) G' := ⟨q', hq'm, hG'e⟩
  have hc := (MvPolynomial.isIntegral_iff_isIntegral_coeff (R := C) (S := S)).mp hint
  by_cases hν : ν ∈ F.coeff.support
  · have hb := hN ν (Finset.mem_union_left _ hν)
    obtain ⟨m, hm⟩ := exists_finsuppToIntPair_eq (g := ν + ((N : ℤ), (N : ℤ))) (by simp; omega) (by simp; omega)
    have : F.coeff ν = MvPolynomial.coeff m G' := by
      rw [← polynomialToLaurent_coeff, hG', hm, hφt, coeff_single_mul_apply, one_mul]
      congr 1; abel
    rw [this]; exact hc m
  · rw [Finsupp.notMem_support_iff.mp hν]; exact isIntegral_zero

end

section

open AddMonoidAlgebra

variable {R : Type u} [CommRing R]

lemma augmentation_map {S : Type u} [CommRing S] (f : R →+* S) (F : AddMonoidAlgebra R (ℤ × ℤ)) :
    augmentation (mapRingHom (ℤ × ℤ) f F) = f (augmentation F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single g r => rw [mapRingHom_single, augmentation_single, augmentation_single]

lemma diagonalCoaction_map {S : Type u} [CommRing S] (f : R →+* S) (F : AddMonoidAlgebra R (ℤ × ℤ)) :
    diagonalCoaction (mapRingHom (ℤ × ℤ) f F) = mapRingHom (ℤ × ℤ) (mapRingHom (ℤ × ℤ) f) (diagonalCoaction F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single g r => rw [mapRingHom_single, diagonalCoaction_single, diagonalCoaction_single, mapRingHom_single, mapRingHom_single]

lemma mapRingHom_injective {S : Type u} [CommRing S] (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (mapRingHom (ℤ × ℤ) f) := by
  intro x y h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have := congrArg (fun F => F.coeff g) h
  simp only [AddMonoidAlgebra.coeff_mapRingHom] at this
  exact hf this

variable {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}

lemma isUnit_map_coaction_self (f : R) (hf : γ f = single 0 f) :
    IsUnit (((mapRingHom (ℤ × ℤ) (algebraMap R (Localization.Away f))).comp γ) f) := by
  rw [RingHom.comp_apply, hf, mapRingHom_single]
  exact isUnit_single_of_isUnit _ (IsLocalization.Away.algebraMap_isUnit f)

noncomputable def coactionAway (f : R) (hf : γ f = single 0 f) :
    Localization.Away f →+* AddMonoidAlgebra (Localization.Away f) (ℤ × ℤ) :=
  IsLocalization.Away.lift f (isUnit_map_coaction_self f hf)

lemma coactionAway_algebraMap (f : R) (hf : γ f = single 0 f) (x : R) :
    coactionAway f hf (algebraMap R _ x) = mapRingHom (ℤ × ℤ) (algebraMap R (Localization.Away f)) (γ x) :=
  IsLocalization.Away.lift_eq _ _ _

lemma IsTorusCoaction.away (h : IsTorusCoaction γ) (f : R) (hf : γ f = single 0 f) : IsTorusCoaction (coactionAway f hf) := by
  constructor
  · have e : augmentation.comp (coactionAway f hf) = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext x
      simp only [RingHom.comp_apply, coactionAway_algebraMap, augmentation_map, h.augmentation_comp, RingHom.id_apply]
    intro x; exact RingHom.congr_fun e x
  · have e : (mapRingHom (ℤ × ℤ) (coactionAway f hf)).comp (coactionAway f hf) = diagonalCoaction.comp (coactionAway f hf) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext x
      simp only [RingHom.comp_apply, coactionAway_algebraMap]
      rw [diagonalCoaction_map, ← h.coassoc x, ← RingHom.comp_apply (mapRingHom (ℤ × ℤ) (coactionAway f hf)),
        ← mapRingHom_comp, ← RingHom.comp_apply (mapRingHom (ℤ × ℤ) (mapRingHom (ℤ × ℤ) _)),
        ← mapRingHom_comp]
      rw [show (coactionAway f hf).comp (algebraMap R (Localization.Away f)) = _ from
        IsLocalization.Away.lift_comp (S := Localization.Away f) f (isUnit_map_coaction_self f hf)]
    intro x; exact RingHom.congr_fun e x

end

section

open AddMonoidAlgebra Polynomial

theorem isIntegral_coeff_coaction {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]
    (γ' : L →+* AddMonoidAlgebra L (ℤ × ℤ)) (C : Subalgebra R L)
    (hC : ∀ c ∈ C, ∀ ν, (γ' c).coeff ν ∈ C) {z : L} (hz : IsIntegral C z) (ν : ℤ × ℤ) :
    IsIntegral C ((γ' z).coeff ν) := by
  classical
  let γCf : C → AddMonoidAlgebra C (ℤ × ℤ) := fun c =>
    ∑ μ ∈ (γ' c).coeff.support, single μ (⟨(γ' c).coeff μ, hC c.1 c.2 μ⟩ : C)
  have spec : ∀ c : C, mapRingHom (ℤ × ℤ) (C.val : C →+* L) (γCf c) = γ' c := by
    intro c
    simp only [γCf, map_sum, mapRingHom_single]
    conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single (γ' c)]
    rfl
  have hinj := mapRingHom_injective (C.val : C →+* L) Subtype.val_injective
  let γC : C →+* AddMonoidAlgebra C (ℤ × ℤ) :=
    { toFun := γCf
      map_one' := hinj (by rw [spec, OneMemClass.coe_one, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, spec, spec, spec, MulMemClass.coe_mul, map_mul])
      map_zero' := hinj (by rw [spec, ZeroMemClass.coe_zero, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, spec, spec, spec, AddMemClass.coe_add, map_add]) }
  have hcomp : (mapRingHom (ℤ × ℤ) (algebraMap C L)).comp γC = γ'.comp (algebraMap C L) := by
    ext1 c; exact spec c
  obtain ⟨p, hp, hpz⟩ := hz
  refine isIntegral_coeff_of_monic_eval (C := C) (S := L) (γ' z) (p.map γC) (hp.map γC) ?_ ν
  rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpz, map_zero]

end

section

open AddMonoidAlgebra Polynomial

variable {R R₀ : Type u} [CommRing R] [CommRing R₀] {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}

lemma awayMap_injective {ρ : R₀ →+* R} (hρinj : Function.Injective ρ) (g : R₀) :
    Function.Injective (Localization.awayMap ρ g) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨r, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) y
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk'] at hy
  rw [IsLocalization.mk'_eq_zero_iff] at hy ⊢
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := hy
  refine ⟨⟨g ^ k, k, rfl⟩, hρinj ?_⟩
  rw [map_mul, map_pow, map_zero]; exact hk

lemma awayMap_algebraMap (ρ : R₀ →+* R) (g r : R₀) :
    Localization.awayMap ρ g (algebraMap R₀ _ r) = algebraMap R _ (ρ r) := by
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

variable {ρ : R₀ →+* R} (hρ : ∀ z, γ z = single 0 z ↔ z ∈ Set.range ρ) (g : R₀)

include hρ in
lemma coaction_map_eq_single_zero : γ (ρ g) = single 0 (ρ g) := (hρ _).mpr ⟨g, rfl⟩

lemma coactionAway_awayMap (y : Localization.Away g) :
    coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) (Localization.awayMap ρ g y) = single 0 (Localization.awayMap ρ g y) := by
  have e : (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g)).comp (Localization.awayMap ρ g) =
      (algebraMap _ (AddMonoidAlgebra (Localization.Away (ρ g)) (ℤ × ℤ))).comp (Localization.awayMap ρ g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext1 r
    simp only [RingHom.comp_apply, awayMap_algebraMap, coactionAway_algebraMap, (hρ _).mpr ⟨r, rfl⟩, mapRingHom_single]
    rfl
  exact RingHom.congr_fun e y

lemma exists_awayMap_eq_of_degree_zero (hγ : IsTorusCoaction γ) (t : Localization.Away (ρ g)) (ht : coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) t = single 0 t) :
    ∃ y, Localization.awayMap ρ g y = t := by
  obtain ⟨n, x, hx⟩ := IsLocalization.Away.surj (ρ g) t
  have e := congrArg (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g)) hx
  rw [map_mul, map_pow, ht, coactionAway_algebraMap, coaction_map_eq_single_zero hρ g, mapRingHom_single, coactionAway_algebraMap, single_pow, single_mul_single] at e
  have e2 := congrArg (fun F => F.coeff 0) e
  simp only [smul_zero, add_zero, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    AddMonoidAlgebra.coeff_mapRingHom] at e2
  obtain ⟨r, hr⟩ := (hρ _).mp (hγ.apply_coeff x 0)
  refine ⟨IsLocalization.mk' _ r (⟨g ^ n, n, rfl⟩ : Submonoid.powers g), ?_⟩
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul]
  simp only [map_pow]
  rw [hr, ← e2]

def blowupChartSubalgebra (I : Ideal R) (f : R) : Subalgebra R (Localization.Away f) :=
  Algebra.adjoin R {x | ∃ a ∈ I, x = algebraMap R (Localization.Away f) a * IsLocalization.Away.invSelf f}

lemma coeff_coactionAway_mem_blowupChartSubalgebra (I : Ideal R) (hI : I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))))
    (f : R) (hf : γ f = single 0 f) : ∀ c ∈ blowupChartSubalgebra I f, ∀ ν, (coactionAway f hf c).coeff ν ∈ blowupChartSubalgebra I f := by
  classical
  have hinv : coactionAway f hf (IsLocalization.Away.invSelf f) = single 0 (IsLocalization.Away.invSelf f) := by
    have := coaction_inverse_homogeneous (γ := coactionAway f hf) (a := algebraMap R (Localization.Away f) f) (g := 0)
      (by rw [coactionAway_algebraMap, hf, mapRingHom_single]) (IsLocalization.Away.mul_invSelf f)
    simpa using this
  intro c hc
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro ν
    rw [map_mul, hinv, coeff_mul_single_apply, coactionAway_algebraMap, AddMonoidAlgebra.coeff_mapRingHom]
    simp only [neg_zero, add_zero]
    exact Algebra.subset_adjoin ⟨_, coeff_coaction_mem I hI ha ν, rfl⟩
  | algebraMap r =>
    intro ν
    rw [coactionAway_algebraMap, AddMonoidAlgebra.coeff_mapRingHom]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    intro ν; rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx ν) (hy ν)
  | mul x y _ _ hx hy =>
    intro ν
    rw [map_mul, AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Subalgebra.sum_mem _ (fun μ _ => Subalgebra.sum_mem _ (fun μ' _ => ?_))
    split_ifs
    · exact mul_mem (hx μ) (hy μ')
    · exact zero_mem _

lemma coeff_coactionAway_mem_normalizedBlowupChartSubalgebra (I : Ideal R) (hI : I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))))
    (f : R) (hf : γ f = single 0 f) {z : Localization.Away f} (hz : z ∈ normalizedBlowupChartSubalgebra I f) (ν : ℤ × ℤ) :
    (coactionAway f hf z).coeff ν ∈ normalizedBlowupChartSubalgebra I f :=
  isIntegral_coeff_coaction (coactionAway f hf) (blowupChartSubalgebra I f) (coeff_coactionAway_mem_blowupChartSubalgebra I hI f hf) hz ν

end

section

open AddMonoidAlgebra Polynomial

variable {R R₀ : Type u} [CommRing R] [CommRing R₀] {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}
variable {ρ : R₀ →+* R} (hρ : ∀ z, γ z = single 0 z ↔ z ∈ Set.range ρ) (g : R₀)

lemma awayMap_invSelf : Localization.awayMap ρ g (IsLocalization.Away.invSelf g) = IsLocalization.Away.invSelf (ρ g) := by
  have h1 : algebraMap R (Localization.Away (ρ g)) (ρ g) * Localization.awayMap ρ g (IsLocalization.Away.invSelf g) = 1 := by
    rw [← awayMap_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  exact (IsLocalization.Away.algebraMap_isUnit (ρ g)).mul_left_cancel
    (h1.trans (IsLocalization.Away.mul_invSelf (ρ g)).symm)

lemma blowupChartSubalgebra_le_span_awayMap (I : Ideal R) (hmap : Ideal.map ρ (Ideal.comap ρ I) = I) :
    ∀ c ∈ blowupChartSubalgebra I (ρ g), c ∈ Submodule.span R
      (Localization.awayMap ρ g '' (blowupChartSubalgebra (Ideal.comap ρ I) g : Set (Localization.Away g))) := by
  set Msp := Submodule.span R
      (Localization.awayMap ρ g '' (blowupChartSubalgebra (Ideal.comap ρ I) g : Set (Localization.Away g))) with hMsp
  have hgen : ∀ e ∈ blowupChartSubalgebra (Ideal.comap ρ I) g, Localization.awayMap ρ g e ∈ Msp :=
    fun e he => Submodule.subset_span ⟨e, he, rfl⟩
  intro c hc
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [← hmap, Ideal.map] at ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      have : algebraMap R (Localization.Away (ρ g)) (ρ b) * IsLocalization.Away.invSelf (ρ g) =
          Localization.awayMap ρ g (algebraMap R₀ _ b * IsLocalization.Away.invSelf g) := by
        rw [map_mul, awayMap_algebraMap, awayMap_invSelf]
      rw [this]
      exact hgen _ (Algebra.subset_adjoin ⟨b, hb, rfl⟩)
    | zero => rw [map_zero, zero_mul]; exact Msp.zero_mem
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact Msp.add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
      exact Msp.smul_mem r hx
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (Localization.awayMap ρ g)]
    exact Msp.smul_mem r (hgen 1 (one_mem _))
  | add x y _ _ hx hy => exact Msp.add_mem hx hy
  | mul x y hxm hym hx hy =>
    clear hxm hym
    induction hx using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨e, he, rfl⟩ := hx'
      induction hy using Submodule.span_induction with
      | mem y' hy' =>
        obtain ⟨e', he', rfl⟩ := hy'
        rw [← map_mul]; exact hgen _ (mul_mem he he')
      | zero => rw [mul_zero]; exact Msp.zero_mem
      | add y₁ y₂ _ _ h₁ h₂ => rw [mul_add]; exact Msp.add_mem h₁ h₂
      | smul r y' _ h => rw [mul_smul_comm]; exact Msp.smul_mem r h
    | zero => rw [zero_mul]; exact Msp.zero_mem
    | add x₁ x₂ _ _ h₁ h₂ => rw [add_mul]; exact Msp.add_mem h₁ h₂
    | smul r x' _ h => rw [smul_mul_assoc]; exact Msp.smul_mem r h

lemma coeff_zero_coactionAway_mem_image (hγ : IsTorusCoaction γ) (𝔞 : Ideal R₀) :
    ∀ c ∈ Submodule.span R (Localization.awayMap ρ g '' (blowupChartSubalgebra 𝔞 g : Set (Localization.Away g))),
      ∀ s : R, ∃ e ∈ blowupChartSubalgebra 𝔞 g, (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) (algebraMap R _ s * c)).coeff 0 = Localization.awayMap ρ g e := by
  intro c hc
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    intro s
    obtain ⟨s₀, hs₀⟩ := (hρ _).mp (hγ.apply_coeff s 0)
    refine ⟨algebraMap R₀ _ s₀ * e, mul_mem (Subalgebra.algebraMap_mem _ _) he, ?_⟩
    rw [map_mul, coactionAway_awayMap hρ g, coactionAway_algebraMap, coeff_mul_single_apply, AddMonoidAlgebra.coeff_mapRingHom, map_mul,
      awayMap_algebraMap, hs₀]
    simp
  | zero => intro s; exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    intro s
    obtain ⟨e₁, he₁, h₁⟩ := hx s
    obtain ⟨e₂, he₂, h₂⟩ := hy s
    refine ⟨e₁ + e₂, add_mem he₁ he₂, ?_⟩
    rw [mul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, map_add]
  | smul r x _ hx =>
    intro s
    obtain ⟨e, he, h⟩ := hx (s * r)
    refine ⟨e, he, ?_⟩
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, h]

include hρ in
lemma mem_normalizedBlowupChartSubalgebra_of_awayMap (hρinj : Function.Injective ρ) (hγ : IsTorusCoaction γ) (I : Ideal R)
    (hmap : Ideal.map ρ (Ideal.comap ρ I) = I) (y : Localization.Away g)
    (hy : Localization.awayMap ρ g y ∈ normalizedBlowupChartSubalgebra I (ρ g)) : y ∈ normalizedBlowupChartSubalgebra (Ideal.comap ρ I) g := by
  classical
  set aw := Localization.awayMap ρ g with haw
  set γL := coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) with hγL
  obtain ⟨p, hp, hpt⟩ := (hy : IsIntegral (blowupChartSubalgebra I (ρ g)) (aw y))
  set n := p.natDegree with hn
  have hE : ∀ i, ∃ e ∈ blowupChartSubalgebra (Ideal.comap ρ I) g, (γL ((p.coeff i : blowupChartSubalgebra I (ρ g)) : Localization.Away (ρ g))).coeff 0 = aw e := by
    intro i
    obtain ⟨e, he, h⟩ := coeff_zero_coactionAway_mem_image hρ g hγ (Ideal.comap ρ I) _
      (blowupChartSubalgebra_le_span_awayMap g I hmap _ (p.coeff i).2) 1
    exact ⟨e, he, by rw [map_one, one_mul] at h; exact h⟩
  choose E hEm hEq using hE
  have hawinj := awayMap_injective hρinj g
  have ht0 : γL (aw y) = single 0 (aw y) := coactionAway_awayMap hρ g y
  have hsum : ∑ i ∈ Finset.range (n + 1), aw (E i) * aw y ^ i = 0 := by
    have e0 : p.eval₂ (algebraMap (blowupChartSubalgebra I (ρ g)) _) (aw y) =
        ∑ i ∈ Finset.range (n + 1), ((p.coeff i : blowupChartSubalgebra I (ρ g)) : Localization.Away (ρ g)) * aw y ^ i :=
      Polynomial.eval₂_eq_sum_range _ _
    have e1 := congrArg (fun z => (γL z).coeff 0) (e0.symm.trans hpt)
    simp only [map_sum, map_mul, map_pow, ht0, single_pow, smul_zero, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, coeff_mul_single_apply, neg_zero, add_zero, map_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at e1
    rw [← e1]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hEq]
  have hEn : E n = 1 := by
    apply hawinj
    rw [← hEq, map_one, hp.coeff_natDegree, OneMemClass.coe_one, map_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  let q : Polynomial (blowupChartSubalgebra (Ideal.comap ρ I) g) :=
    ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (⟨E i, hEm i⟩ : blowupChartSubalgebra (Ideal.comap ρ I) g)
  have hqc : ∀ i, q.coeff i = if i ≤ n then (⟨E i, hEm i⟩ : blowupChartSubalgebra (Ideal.comap ρ I) g) else 0 := by
    intro i
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range]
  have hqm : q.Monic := by
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one n ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hqc, if_neg (by exact_mod_cast not_le.mpr hi)]
    · rw [hqc, if_pos le_rfl]; exact Subtype.ext hEn
  have hq0 : q.eval₂ (algebraMap (blowupChartSubalgebra (Ideal.comap ρ I) g) (Localization.Away g)) y = 0 := by
    apply hawinj
    rw [map_zero, ← hsum, Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    rfl
  exact ⟨q, hqm, hq0⟩

end

section

open AddMonoidAlgebra TensorProduct

variable {R R₀ : Type u} [CommRing R] [CommRing R₀] {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}

lemma coaction_units_zpow_homogeneous (U₁ U₂ : Rˣ) (hU₁ : γ U₁ = single (1, 0) (U₁ : R)) (hU₂ : γ U₂ = single (0, 1) (U₂ : R))
    (ν : ℤ × ℤ) : γ ((U₁ ^ ν.1 * U₂ ^ ν.2 : Rˣ) : R) = single ν ((U₁ ^ ν.1 * U₂ ^ ν.2 : Rˣ) : R) := by
  rw [Units.val_mul, map_mul, coaction_zpow_homogeneous U₁ hU₁, coaction_zpow_homogeneous U₂ hU₂, single_mul_single]
  congr 1
  ext <;> simp

lemma awayMap_mem_blowupChartSubalgebra (ρ : R₀ →+* R) (I : Ideal R) (g : R₀) :
    ∀ e ∈ blowupChartSubalgebra (Ideal.comap ρ I) g, Localization.awayMap ρ g e ∈ blowupChartSubalgebra I (ρ g) := by
  intro e he
  induction he using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [map_mul, awayMap_algebraMap, awayMap_invSelf]
    exact Algebra.subset_adjoin ⟨ρ b, hb, rfl⟩
  | algebraMap r => rw [awayMap_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

lemma awayMap_mem_normalizedBlowupChartSubalgebra (ρ : R₀ →+* R) (I : Ideal R) (g : R₀) (y : Localization.Away g)
    (hy : y ∈ normalizedBlowupChartSubalgebra (Ideal.comap ρ I) g) : Localization.awayMap ρ g y ∈ normalizedBlowupChartSubalgebra I (ρ g) := by
  let φ : blowupChartSubalgebra (Ideal.comap ρ I) g →+* blowupChartSubalgebra I (ρ g) :=
    ((Localization.awayMap ρ g).comp (blowupChartSubalgebra (Ideal.comap ρ I) g).val.toRingHom).codRestrict (blowupChartSubalgebra I (ρ g))
      (fun x => awayMap_mem_blowupChartSubalgebra ρ I g x.1 x.2)
  exact IsIntegral.map_of_comp_eq φ (Localization.awayMap ρ g) (by ext; rfl) (hy : IsIntegral _ y)

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts
