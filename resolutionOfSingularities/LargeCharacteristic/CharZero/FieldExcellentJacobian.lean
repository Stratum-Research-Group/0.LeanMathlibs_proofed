import Mathlib

noncomputable section

namespace LargeCharacteristic.CharZero

open IsLocalRing TensorProduct KaehlerDifferential

theorem jacobianZero_exists_minor {K : Type*} [Field K] {m h : ℕ} (w : Fin h → Fin m → K)
    (hw : LinearIndependent K w) :
    ∃ e : Fin h → Fin m, (Matrix.of fun i j => w j (e i)).det ≠ 0 := by
  classical
  let A : Matrix (Fin m) (Fin h) K := Matrix.of fun i j => w j i
  have hAT : A.transpose.row = w := by ext j i; rfl
  have hrank : Module.finrank K (Submodule.span K (Set.range A.row)) = h := by
    rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row,
      hAT, finrank_span_eq_card hw, Fintype.card_fin]
  have htop : Submodule.span K (Set.range A.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ K (Fin h → K) := Module.Basis.mk hli (hspan.trans htop).ge
  have hcard : Fintype.card κ = h := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let σ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hM : (Matrix.of fun i j => w j ((a ∘ σ) i)).row = (A.row ∘ a) ∘ σ := by ext i j; rfl
  have hunit : IsUnit (Matrix.of fun i j => w j ((a ∘ σ) i)) := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit, hM]
    exact hli.comp σ σ.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

private theorem jacobianZero_cotangent {S : Type*} [CommRing S] [IsLocalRing S] {ι : Type*}
    [Fintype ι] (x : ι → S) (hx : ∀ i, x i ∈ maximalIdeal S)
    (hind : ∀ a : ι → S, ∑ i, a i * x i ∈ maximalIdeal S ^ 2 → ∀ i, a i ∈ maximalIdeal S) :
    LinearIndependent (ResidueField S) (fun i => (maximalIdeal S).toCotangent ⟨x i, hx i⟩) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  choose a ha using fun i => residue_surjective (c i)
  have hmem : ∑ i, a i * x i ∈ maximalIdeal S :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)
  have hsum : (⟨∑ i, a i * x i, hmem⟩ : maximalIdeal S) =
      ∑ i, a i • (⟨x i, hx i⟩ : maximalIdeal S) := by
    ext1
    simp [smul_eq_mul]
  have h1 : (maximalIdeal S).toCotangent ⟨∑ i, a i * x i, hmem⟩ = 0 := by
    rw [← hc, hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← ha i, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at h1
  rw [← ha i, residue_eq_zero_iff]
  exact hind a h1 i

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

private theorem jacobianZero_formallySmooth (Q : Ideal (MvPolynomial (Fin m) k)) [Q.IsPrime] :
    Algebra.FormallySmooth k (ResidueField (Localization.AtPrime Q)) := by
  have : Algebra.EssFiniteType k (ResidueField (Localization.AtPrime Q)) :=
    inferInstanceAs (Algebra.EssFiniteType k
      (Localization.AtPrime Q ⧸ maximalIdeal (Localization.AtPrime Q)))
  infer_instance

private theorem jacobianZero_injective (Q : Ideal (MvPolynomial (Fin m) k)) [Q.IsPrime] :
    Function.Injective (cotangentComplexBaseChange k (ResidueField (Localization.AtPrime Q))
      (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) := by
  have := jacobianZero_formallySmooth Q
  have : Module.Free (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄k] :=
    Module.free_of_flat_of_isLocalRing
  refine (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange
    (R := k) (S := ResidueField (Localization.AtPrime Q)) (Localization.AtPrime Q)
    (ResidueField (Localization.AtPrime Q)) residue_surjective (Ideal.fg_of_isNoetherianRing _)
    (by rw [IsLocalRing.maximalIdeal_eq_bot]; exact bot_le)).mp inferInstance

theorem jacobianZero_exists_det (Q : Ideal (MvPolynomial (Fin m) k)) [Q.IsPrime] {h : ℕ}
    (g : Fin h → MvPolynomial (Fin m) k) (hg : ∀ j, g j ∈ Q)
    (hind : ∀ a : Fin h → Localization.AtPrime Q,
      ∑ j, a j * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Q) (g j) ∈
        maximalIdeal (Localization.AtPrime Q) ^ 2 → ∀ j, a j ∈ maximalIdeal (Localization.AtPrime Q)) :
    ∃ e : Fin h → Fin m, (Matrix.of fun i j => MvPolynomial.pderiv (e i) (g j)).det ∉ Q := by
  classical
  have hxm : ∀ j, algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Q) (g j) ∈
      maximalIdeal (Localization.AtPrime Q) := fun j => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ (hg j)
  have hle : RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q)))
      ≤ maximalIdeal (Localization.AtPrime Q) := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, ker_residue]
  have hxk : ∀ j, algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Q) (g j) ∈
      RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) :=
    fun j => by
      rw [RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq, residue_eq_zero_iff]; exact hxm j
  let u : Fin h → ResidueField (Localization.AtPrime Q) ⊗[Localization.AtPrime Q]
      RingHom.ker (algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) :=
    fun j => (1 : ResidueField (Localization.AtPrime Q)) ⊗ₜ ⟨_, hxk j⟩
  let F := LinearMap.liftBaseChange (ResidueField (Localization.AtPrime Q))
    ((maximalIdeal (Localization.AtPrime Q)).toCotangent ∘ₗ Submodule.inclusion hle)
  have hu : LinearIndependent (ResidueField (Localization.AtPrime Q)) u := by
    refine LinearIndependent.of_comp F ?_
    have hFu : ⇑F ∘ u = fun j => (maximalIdeal (Localization.AtPrime Q)).toCotangent ⟨_, hxm j⟩ := by
      ext1 j
      simp only [Function.comp_apply, u, F, LinearMap.liftBaseChange_tmul, one_smul,
        LinearMap.coe_comp]
      rfl
    rw [hFu]
    exact jacobianZero_cotangent _ hxm hind
  have hv := hu.map' _ (LinearMap.ker_eq_bot.mpr (jacobianZero_injective Q))
  let ψ := Fintype.linearCombination (ResidueField (Localization.AtPrime Q))
    (fun i : Fin m => (1 : ResidueField (Localization.AtPrime Q)) ⊗ₜ[Localization.AtPrime Q]
      KaehlerDifferential.D k (Localization.AtPrime Q)
        (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Q) (MvPolynomial.X i)))
  let w : Fin h → Fin m → ResidueField (Localization.AtPrime Q) := fun j i =>
    algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))
      (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Q) (MvPolynomial.pderiv i (g j)))
  have hcomp : ⇑(cotangentComplexBaseChange k (ResidueField (Localization.AtPrime Q))
      (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))) ∘ u = ⇑ψ ∘ w := by
    ext1 j
    simp only [Function.comp_apply, u, cotangentComplexBaseChange_tmul, kerToTensor_apply, one_smul,
      ψ, Fintype.linearCombination_apply, w]
    rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin m) k) (Localization.AtPrime Q),
      ← (KaehlerDifferential.mvPolynomialBasis k (Fin m)).sum_repr
        (KaehlerDifferential.D k (MvPolynomial (Fin m) k) (g j)), map_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
      KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D,
      ← algebraMap_smul (Localization.AtPrime Q), TensorProduct.tmul_smul,
      algebraMap_smul]
    rw [algebraMap_smul, algebraMap_smul]
  have hw : LinearIndependent (ResidueField (Localization.AtPrime Q)) w :=
    LinearIndependent.of_comp ψ (hcomp ▸ hv)
  obtain ⟨e, he⟩ := jacobianZero_exists_minor w hw
  refine ⟨e, fun hdet => he ?_⟩
  have hM : (Matrix.of fun i j => w j (e i)) =
      ((algebraMap (Localization.AtPrime Q) (ResidueField (Localization.AtPrime Q))).comp
        (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Q))).mapMatrix
        (Matrix.of fun i j => MvPolynomial.pderiv (e i) (g j)) := by
    ext i j; rfl
  rw [hM, ← RingHom.map_det, RingHom.comp_apply, IsLocalRing.ResidueField.algebraMap_eq,
    residue_eq_zero_iff, ← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ hdet

theorem jacobianZero_exists (r : Ideal (MvPolynomial (Fin m) k)) [r.IsPrime] :
    ∃ (h : ℕ) (g : Fin h → MvPolynomial (Fin m) k) (e : Fin h → Fin m), (∀ j, g j ∈ r) ∧
      Ideal.span (Set.range fun j =>
        algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r) (g j)) =
          maximalIdeal (Localization.AtPrime r) ∧
      (Matrix.of fun i j => MvPolynomial.pderiv (e i) (g j)).det ∉ r := by
  classical
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing r
  have hx : ∀ t : {t // t ∈ s},
      algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r) t.1 ∈
        maximalIdeal (Localization.AtPrime r) := fun t => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.mem_map_of_mem _ ?_
    rw [← hs]
    exact Ideal.subset_span (Finset.mem_coe.mpr t.2)
  let x : {t // t ∈ s} → maximalIdeal (Localization.AtPrime r) := fun t => ⟨_, hx t⟩
  have hsub : ∀ T : Set (maximalIdeal (Localization.AtPrime r)),
      Submodule.span (Localization.AtPrime r) T = ⊤ →
      Ideal.span (Subtype.val '' T) = maximalIdeal (Localization.AtPrime r) := by
    intro T hT
    have := congrArg (Submodule.map (maximalIdeal (Localization.AtPrime r)).subtype) hT
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at this
    exact this
  have hspan : Submodule.span (Localization.AtPrime r) (Set.range x) = ⊤ := by
    apply Submodule.map_injective_of_injective
      (f := (maximalIdeal (Localization.AtPrime r)).subtype) Subtype.val_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    refine Eq.trans ?_ Localization.AtPrime.map_eq_maximalIdeal
    have hms := Ideal.map_span (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r))
      (s : Set (MvPolynomial (Fin m) k))
    rw [hs] at hms
    rw [hms]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t.1, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨x ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, rfl⟩
  have htop := (CotangentSpace.span_image_eq_top_iff (R := Localization.AtPrime r)
    (s := Set.range x)).mpr hspan
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' (ResidueField (Localization.AtPrime r))
    ((maximalIdeal (Localization.AtPrime r)).toCotangent ∘ x)
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let σ := (Fintype.equivFin ι).symm
  let g : Fin (Fintype.card ι) → MvPolynomial (Fin m) k := fun j => (a (σ j)).1
  have hg : ∀ j, g j ∈ r := fun j => by
    rw [← hs]
    exact Ideal.subset_span (Finset.mem_coe.mpr (a (σ j)).2)
  have hli' : LinearIndependent (ResidueField (Localization.AtPrime r))
      (fun j => (maximalIdeal (Localization.AtPrime r)).toCotangent (x (a (σ j)))) :=
    hli.comp σ σ.injective
  have hind : ∀ c : Fin (Fintype.card ι) → Localization.AtPrime r,
      ∑ j, c j * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r) (g j) ∈
        maximalIdeal (Localization.AtPrime r) ^ 2 → ∀ j, c j ∈ maximalIdeal (Localization.AtPrime r) := by
    intro c hc j
    have hmem : ∑ j, c j * algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r) (g j) ∈
        maximalIdeal (Localization.AtPrime r) :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hx (a (σ j)))
    have h0 := (Ideal.toCotangent_eq_zero _ ⟨_, hmem⟩).mpr hc
    have hsum : (⟨_, hmem⟩ : maximalIdeal (Localization.AtPrime r)) = ∑ j, c j • x (a (σ j)) := by
      ext1
      simp [smul_eq_mul, x, g]
    rw [hsum, map_sum] at h0
    have h1 : ∑ j, residue (Localization.AtPrime r) (c j) •
        (maximalIdeal (Localization.AtPrime r)).toCotangent (x (a (σ j))) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
    have := Fintype.linearIndependent_iff.mp hli' _ h1 j
    rwa [residue_eq_zero_iff] at this
  have hspan' : Ideal.span (Set.range fun j =>
      algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime r) (g j)) =
        maximalIdeal (Localization.AtPrime r) := by
    have hT : Submodule.span (Localization.AtPrime r) (Set.range (x ∘ a)) = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff, ← Set.range_comp, ← htop, ← Set.range_comp]
      exact hsp
    rw [← hsub _ hT]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨x (a (σ j)), ⟨σ j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨σ.symm i, by simp [g, x]⟩
  obtain ⟨e, he⟩ := jacobianZero_exists_det r g hg hind
  exact ⟨_, g, e, hg, hspan', he⟩

end LargeCharacteristic.CharZero

end
