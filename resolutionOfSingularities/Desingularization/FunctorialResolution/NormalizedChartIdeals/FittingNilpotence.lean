import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartEmbedding.ChartEmbedding
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartIdeals

open Desingularization.FunctorialResolution.FormalTubes

section

private theorem fitting_eq_top_of_span_aux {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n j : ℕ} (m : Fin n → M) (hm : Submodule.span R (Set.range m) = ⊤) (hj : n ≤ j) :
    fittingIdeal R M j = ⊤ := by
  rw [Ideal.eq_top_iff_one, fittingIdeal.eq_1]
  have h0 : n - j = 0 := Nat.sub_eq_zero_of_le hj
  haveI : IsEmpty (Fin (n - j)) := by rw [h0]; infer_instance
  refine Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ?_))
  exact Ideal.subset_span ⟨fun _ _ => 0, Function.Embedding.ofIsEmpty, fun a => isEmptyElim a,
    (Matrix.det_isEmpty).symm⟩

theorem fittingIdeal_field_eq_top_of_finrank_le {F V : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {D j : ℕ} (hV : Module.finrank F V = D) (hj : D ≤ j) : fittingIdeal F V j = ⊤ := by
  classical
  exact fitting_eq_top_of_span_aux (Module.finBasis F V) (Module.finBasis F V).span_eq (by omega)

theorem fittingIdeal_field_eq_bot_of_lt_finrank {F V : Type u} [Field F] [AddCommGroup V] [Module F V]
    {D j : ℕ} (hV : Module.finrank F V = D) (hj : j < D) : fittingIdeal F V j = ⊥ := by
  haveI : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  rw [eq_bot_iff, fittingIdeal.eq_1]
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  rw [Ideal.span_le]
  rintro x ⟨r, c, hr, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot]
  by_contra hdet
  let L : (Fin n → F) →ₗ[F] V := Fintype.linearCombination F m
  have hL : LinearMap.range L = ⊤ := by
    rw [Fintype.range_linearCombination]; exact hm
  have hker : ∀ a, r a ∈ LinearMap.ker L := fun a => by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]; exact hr a
  have hrow : LinearIndependent F (fun a => (Matrix.of fun a b => r a (c b)) a) :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  let P : (Fin n → F) →ₗ[F] (Fin (n - j) → F) := LinearMap.funLeft F F c
  have hr' : LinearIndependent F r := LinearIndependent.of_comp P hrow
  let r' : Fin (n - j) → LinearMap.ker L := fun a => ⟨r a, hker a⟩
  have hr'' : LinearIndependent F r' := LinearIndependent.of_comp (LinearMap.ker L).subtype hr'
  have hcard := hr''.fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hL, finrank_top, Module.finrank_fin_fun, hV] at hrn
  rw [Fintype.card_fin] at hcard
  omega

end

section

theorem fittingIdeal_eq_top_of_fiberRank_le_module {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {D j : ℕ}
    (hj : D ≤ j) (h : ∀ P : PrimeSpectrum R,
      Module.finrank P.asIdeal.ResidueField (TensorProduct R P.asIdeal.ResidueField M) = D) :
    fittingIdeal R M j = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  let Q : PrimeSpectrum R := ⟨P, hPmax.isPrime⟩
  have hbc := fittingIdeal_baseChange R Q.asIdeal.ResidueField M j inferInstance
  rw [fittingIdeal_field_eq_top_of_finrank_le (h Q) hj] at hbc
  have hbot : Ideal.map (algebraMap R Q.asIdeal.ResidueField) (fittingIdeal R M j) = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact hle hx
  exact top_ne_bot (hbc.trans hbot)

theorem isNilpotent_of_mem_fittingIdeal_of_lt_fiberRank_module {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] {D j : ℕ}
    (hj : j < D) (h : ∀ P : PrimeSpectrum R,
      Module.finrank P.asIdeal.ResidueField (TensorProduct R P.asIdeal.ResidueField M) = D) :
    ∀ x ∈ fittingIdeal R M j, IsNilpotent x := by
  intro x hx
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  let Q : PrimeSpectrum R := ⟨J, hJ⟩
  have hbc := fittingIdeal_baseChange R Q.asIdeal.ResidueField M j inferInstance
  rw [fittingIdeal_field_eq_bot_of_lt_finrank (h Q) hj] at hbc
  have hx' : algebraMap R Q.asIdeal.ResidueField x ∈ (⊥ : Ideal Q.asIdeal.ResidueField) := by
    rw [hbc]; exact Ideal.mem_map_of_mem _ hx
  rw [Ideal.mem_bot, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at hx'
  exact hx'

private theorem fitting_le_of_linearEquiv_aux {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (j : ℕ) : fittingIdeal R M j ≤ fittingIdeal R N j := by
  rw [fittingIdeal.eq_1, fittingIdeal.eq_1]
  refine iSup_le fun n => iSup_le fun m => iSup_le fun hm => ?_
  have hm' : Submodule.span R (Set.range (e ∘ m)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : e.symm y ∈ Submodule.span R (Set.range m) := hm ▸ Submodule.mem_top
    have h2 := Submodule.apply_mem_span_image_of_mem_span (e : M →ₗ[R] N) hy
    rw [← Set.range_comp] at h2
    simpa using h2
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le (e ∘ m) (le_iSup_of_le hm' le_rfl)))
  refine Ideal.span_mono ?_
  rintro x ⟨r, c, hr, rfl⟩
  refine ⟨r, c, fun a => ?_, rfl⟩
  have := congrArg e (hr a)
  simpa [map_sum, map_smul] using this

theorem exists_pow_mem_fittingIdeal_of_fiberRank_le {k B : Type u} [Field k] [CommRing B] [Algebra k B] (T : B) {D j : ℕ} (hj : D ≤ j)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B)
    (hrel : letI := polynomialAlgebraOf (k := k) T; ∀ P : PrimeSpectrum (Localization.Away T),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away T) P.asIdeal.ResidueField
        (KaehlerDifferential k[X] (Localization.Away T))) = D) :
    letI := polynomialAlgebraOf (k := k) T; ∃ h : ℕ, T ^ h ∈ fittingIdeal B (KaehlerDifferential k[X] B) j := by
  letI := polynomialAlgebraOf (k := k) T
  have hfg' : Algebra.FiniteType k[X] B := hfg
  haveI : Algebra.FinitePresentation B (Localization.Away T) := IsLocalization.Away.finitePresentation T
  haveI : Algebra.FiniteType k[X] (Localization.Away T) := Algebra.FiniteType.trans hfg' inferInstance
  haveI : Algebra.FormallyEtale B (Localization.Away T) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers T)
  have hbase := KaehlerDifferential.isBaseChange_of_formallyEtale k[X] B (Localization.Away T)
  have hbc := fittingIdeal_baseChange B (Localization.Away T) (KaehlerDifferential k[X] B) j inferInstance
  have htopA := fittingIdeal_eq_top_of_fiberRank_le_module hj hrel
  have htop : fittingIdeal (Localization.Away T) (TensorProduct B (Localization.Away T) (KaehlerDifferential k[X] B)) j = ⊤ :=
    top_unique (htopA ▸ fitting_le_of_linearEquiv_aux hbase.equiv.symm j)
  rw [htop] at hbc
  have h1 : (1 : Localization.Away T) ∈
      Ideal.map (algebraMap B (Localization.Away T)) (fittingIdeal B (KaehlerDifferential k[X] B) j) := by
    rw [← hbc]; exact Submodule.mem_top
  obtain ⟨⟨⟨a, haI⟩, ⟨t, ht⟩⟩, ha⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers T) (Localization.Away T)).mp h1
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp ht
  simp only [one_mul] at ha
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers T) (Localization.Away T)).mp ha
  obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
  refine ⟨m + n, ?_⟩
  rw [pow_add]
  simp only at hc'
  rw [hc']
  exact Ideal.mul_mem_left _ _ haI

theorem isNilpotent_of_mem_fittingIdeal_of_lt_fiberRank {k B : Type u} [Field k] [CommRing B] [Algebra k B] (T : B) {D j : ℕ} (hj : j < D)
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] B)
    (hrel : letI := polynomialAlgebraOf (k := k) T; ∀ P : PrimeSpectrum (Localization.Away T),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away T) P.asIdeal.ResidueField
        (KaehlerDifferential k[X] (Localization.Away T))) = D) :
    letI := polynomialAlgebraOf (k := k) T;
    ∀ x ∈ fittingIdeal B (KaehlerDifferential k[X] B) j, ∃ h n : ℕ, T ^ h * x ^ n = 0 := by
  letI := polynomialAlgebraOf (k := k) T
  have hfg' : Algebra.FiniteType k[X] B := hfg
  haveI : Algebra.FinitePresentation B (Localization.Away T) := IsLocalization.Away.finitePresentation T
  haveI : Algebra.FiniteType k[X] (Localization.Away T) := Algebra.FiniteType.trans hfg' inferInstance
  haveI : Algebra.FormallyEtale B (Localization.Away T) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers T)
  have hbase := KaehlerDifferential.isBaseChange_of_formallyEtale k[X] B (Localization.Away T)
  have hbc := fittingIdeal_baseChange B (Localization.Away T) (KaehlerDifferential k[X] B) j inferInstance
  intro x hx
  have hle : Ideal.map (algebraMap B (Localization.Away T)) (fittingIdeal B (KaehlerDifferential k[X] B) j) ≤
      fittingIdeal (Localization.Away T) (KaehlerDifferential k[X] (Localization.Away T)) j := by
    rw [← hbc]; exact fitting_le_of_linearEquiv_aux hbase.equiv j
  obtain ⟨n, hn⟩ := isNilpotent_of_mem_fittingIdeal_of_lt_fiberRank_module hj hrel _
    (hle (Ideal.mem_map_of_mem _ hx))
  rw [← map_pow] at hn
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers T) (Localization.Away T) _).mp hn
  obtain ⟨h, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
  exact ⟨h, n, hc'⟩

end

section

variable {R : Type*} [CommRing R]

theorem mem_finset_sum_of_mem {ι : Type*} (s : Finset ι) (f : ι → Ideal R) {i : ι} (hi : i ∈ s) {x : R}
    (hx : x ∈ f i) : x ∈ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi, Submodule.add_eq_sup]
  exact Submodule.mem_sup_left hx

theorem span_idempotent_mul_span_mul {ε : R} (h : IsIdempotentElem ε) (I : Ideal R) :
    Ideal.span {ε} * (Ideal.span {ε} * I) = Ideal.span {ε} * I := by
  rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, h.eq]

theorem finset_sum_span_eq_top_of_sum_eq_one (s : Finset ℕ) (ε : ℕ → R) (hsum : ∑ D ∈ s, ε D = 1) :
    ∑ D ∈ s, Ideal.span {ε D} = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← hsum]
  exact Ideal.sum_mem _ fun D hD => mem_finset_sum_of_mem s _ hD (Ideal.mem_span_singleton_self _)

theorem sum_idempotent_fitting_eq_span_mul_sup_annihilator (s : Finset ℕ) (ε : ℕ → R) (T : R) (F : ℕ → Ideal R) (hT : T ∈ nonZeroDivisors R)
    (hidem : ∀ D ∈ s, IsIdempotentElem (ε D)) (hsum : ∑ D ∈ s, ε D = 1)
    (hlow : ∀ D ∈ s, ∀ j < D, ∀ x ∈ F j, ε D * x = 0)
    (hhigh : ∀ D ∈ s, ∀ j, D ≤ j → ∃ N : ℕ, ε D * T ^ N ∈ F j) :
    ∑ D ∈ s, Ideal.span {ε D} * (Ideal.span {T} * F D) =
      Ideal.span {T} * (F 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (F D) ⊓ F (D + 1))) := by
  classical
  have key : ∑ D ∈ s, Ideal.span {ε D} * F D =
      F 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (F D) ⊓ F (D + 1)) := by
    apply le_antisymm
    · refine Finset.sum_induction _ (· ≤ F 0 ⊔ ⨆ D : ℕ, (Submodule.annihilator (F D) ⊓ F (D + 1)))
        (fun a b ha hb => ?_) bot_le (fun D hD => ?_)
      · rw [Submodule.add_eq_sup]; exact sup_le ha hb
      · rw [Ideal.span_singleton_mul_le_iff]
        intro z hz
        rcases D with _ | D
        · exact Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hz)
        · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem D ⟨?_, Ideal.mul_mem_left _ _ hz⟩)
          rw [SetLike.mem_coe, Submodule.mem_annihilator]
          intro y hy
          rw [smul_eq_mul, mul_comm (ε (D + 1)) z, mul_assoc, hlow (D + 1) hD D (Nat.lt_succ_self D) y hy,
            mul_zero]
    · have hdecomp : ∀ x : R, (∀ D ∈ s, ε D * x ∈ ∑ D ∈ s, Ideal.span {ε D} * F D) →
          x ∈ ∑ D ∈ s, Ideal.span {ε D} * F D := by
        intro x hx
        have hx1 : x = ∑ D ∈ s, ε D * x := by rw [← Finset.sum_mul, hsum, one_mul]
        rw [hx1]
        exact Ideal.sum_mem _ hx
      refine sup_le ?_ (iSup_le fun D' => ?_)
      · intro x hx
        refine hdecomp x fun D hD => ?_
        rcases Nat.eq_zero_or_pos D with rfl | hpos
        · exact mem_finset_sum_of_mem s _ hD (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx)
        · rw [hlow D hD 0 hpos x hx]; exact zero_mem _
      · intro x hx
        obtain ⟨hann, hxF⟩ := hx
        refine hdecomp x fun D hD => ?_
        rcases lt_trichotomy D (D' + 1) with hlt | heq | hgt
        · obtain ⟨N, hN⟩ := hhigh D hD D' (by omega)
          rw [SetLike.mem_coe, Submodule.mem_annihilator] at hann
          have h0 : x * (ε D * T ^ N) = 0 := by
            have := hann _ hN; rwa [smul_eq_mul] at this
          have h1 : (ε D * x) * T ^ N = 0 := by rw [← h0]; ring
          rw [(mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hT N)).mp h1]
          exact zero_mem _
        · subst heq
          exact mem_finset_sum_of_mem s _ hD (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hxF)
        · rw [hlow D hD (D' + 1) hgt x hxF]; exact zero_mem _
  calc ∑ D ∈ s, Ideal.span {ε D} * (Ideal.span {T} * F D)
        = Ideal.span {T} * ∑ D ∈ s, Ideal.span {ε D} * F D := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun D _ => mul_left_comm _ _ _
    _ = _ := by rw [key]

theorem exists_pow_mem_sum_span_idempotent_mul (s : Finset ℕ) (ε : ℕ → R) (T : R) (F : ℕ → Ideal R)
    (hidem : ∀ D ∈ s, IsIdempotentElem (ε D)) (hsum : ∑ D ∈ s, ε D = 1)
    (hhigh : ∀ D ∈ s, ∀ j, D ≤ j → ∃ N : ℕ, ε D * T ^ N ∈ F j) :
    ∃ N : ℕ, T ^ N ∈ ∑ D ∈ s, Ideal.span {ε D} * (Ideal.span {T} * F D) := by
  classical
  have hex : ∀ D ∈ s, ∃ N : ℕ, ε D * T ^ N ∈ F D := fun D hD => hhigh D hD D le_rfl
  choose! N hN using hex
  refine ⟨1 + ∑ D ∈ s, N D, ?_⟩
  have hsplit : T ^ (1 + ∑ D ∈ s, N D) = ∑ D ∈ s, ε D * T ^ (1 + ∑ D ∈ s, N D) := by
    rw [← Finset.sum_mul, hsum, one_mul]
  rw [hsplit]
  refine Ideal.sum_mem _ fun D hD => mem_finset_sum_of_mem s _ hD ?_
  have hle : N D ≤ ∑ D ∈ s, N D := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hD
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hle
  rw [hM]
  have hid := (hidem D hD).eq
  have hrw : ε D * T ^ (1 + (N D + M)) = ε D * (T * ((ε D * T ^ N D) * T ^ M)) := by
    calc ε D * T ^ (1 + (N D + M)) = (ε D * ε D) * (T * (T ^ N D * T ^ M)) := by rw [hid]; ring
      _ = _ := by ring
  rw [hrw]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_right _ _ (hN D hD)))

end

end Desingularization.FunctorialResolution.NormalizedChartIdeals
