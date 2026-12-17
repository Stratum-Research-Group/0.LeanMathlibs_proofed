import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.TrivialRelations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DimensionPDegreeFlatLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatnessOverJacobsonIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenOfStableUnderGeneralization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatLocusOpen
universe u
open TensorProduct

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem isUnit_algebraMap_atPrime_iff (Q : Ideal B) [Q.IsPrime] (u : B) :
    IsUnit (IsScalarTower.toAlgHom A B (Localization.AtPrime Q) u) ↔ u ∉ Q :=
  IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q u

theorem exists_smul_mem_trivialRelations_of_flat_atPrime (P : Ideal B) [P.IsPrime] (h : Module.Flat A (Localization.AtPrime P)) {l : ℕ} {f : Fin l → A}
    {x : Fin l → B} (hx : ∑ i, f i • x i = 0) : ∃ u ∉ P, u • x ∈ trivialRelations f B := by
  obtain ⟨u, h1, h2⟩ := exists_isUnit_smul_mem_trivialRelations (isLocalizationLike_of_isLocalization (A := A) (D := Localization.AtPrime P) P.primeCompl) (f := f) (x := x)
    (mem_trivialRelations_of_flat (by simp only [← map_smul, ← map_sum, hx, map_zero]))
  exact ⟨u, (isUnit_algebraMap_atPrime_iff P u).1 h1, h2⟩

theorem injective_lift_of_forall_mem_trivialRelations {D : Type u} [CommRing D] [Algebra A D] {l : ℕ} (f : Fin l → A) (I : Ideal A)
    (hI : Submodule.span A (Set.range f) = I) (h : ∀ x : Fin l → D, ∑ i, f i • x i = 0 → x ∈ trivialRelations f D) :
    Function.Injective (TensorProduct.lift ((LinearMap.lsmul A D).comp I.subtype)) := by
  have hf : ∀ i, f i ∈ I := fun i => hI ▸ Submodule.subset_span ⟨i, rfl⟩
  have rep : ∀ z : I ⊗[A] D, ∃ x : Fin l → D, z = ∑ i, (⟨f i, hf i⟩ : I) ⊗ₜ[A] x i := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a d =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
        (hI ▸ a.2 : (a : A) ∈ Submodule.span A (Set.range f))
      refine ⟨fun i => c i • d, ?_⟩
      simp only [← smul_tmul, ← sum_tmul]
      congr 1
      exact Subtype.ext (by simpa using hc.symm)
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, by simp [tmul_add, Finset.sum_add_distrib]⟩
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x, rfl⟩ := rep z
  obtain ⟨k, a, y, h1, h2⟩ := mem_trivialRelations_iff.1 (h x (by simpa using hz))
  simp only [h1, tmul_sum, ← smul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← sum_tmul, show ∑ i, a i j • (⟨f i, hf i⟩ : I) = 0 from
    Subtype.ext (by simpa [mul_comm] using h2 j), zero_tmul]

theorem exists_not_mem_forall_flat_localization_of_flat [IsNoetherianRing A] [Algebra.FiniteType A B] (P : Ideal B) [hP : P.IsPrime]
    (h : Module.Flat A (Localization.AtPrime P)) :
    ∃ g ∉ P, ∀ (Q : Ideal B) [Q.IsPrime], P ≤ Q → g ∉ Q → Module.Flat A (Localization.AtPrime Q) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let I : Ideal A := P.comap (algebraMap A B)
  have hI : I.IsPrime := Ideal.comap_isPrime _ P
  obtain ⟨l, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian I)
  let K : Submodule B (Fin l → B) :=
    LinearMap.ker (Fintype.linearCombination B fun i => algebraMap A B (f i))
  have hK : ∀ x, x ∈ K ↔ ∑ i, f i • x i = 0 := fun x => by
    simp only [K, LinearMap.mem_ker, Fintype.linearCombination_apply, smul_eq_mul, Algebra.smul_def,
      mul_comm]
  obtain ⟨r, k, hk⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian K)
  choose u hu hu' using fun j => exists_smul_mem_trivialRelations_of_flat_atPrime P h ((hK (k j)).1 (hk ▸ Submodule.subset_span ⟨j, rfl⟩))
  have hg₁ : ∀ x ∈ K, (∏ j, u j) • x ∈ trivialRelations f B := by
    classical
    intro x hx
    rw [← hk] at hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hx
    rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← Finset.prod_erase_mul _ u (Finset.mem_univ j), smul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hu' j))
  have : Algebra.FiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  obtain ⟨a, ha, hgen⟩ := exists_ne_zero_pow_smul_mem_trivialRelations (A := A ⧸ I) (C := B ⧸ I.map (algebraMap A B))
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨(∏ j, u j) * algebraMap A B a, fun hm => ?_, fun Q _ hPQ hg => ?_⟩
  · rcases hP.mem_or_mem hm with h1 | h1
    · obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h1
      exact hu j hj
    · exact ha (Ideal.Quotient.eq_zero_iff_mem.2 h1)
  let D := Localization.AtPrime Q
  have hmm : I.map (algebraMap A D) = (I.map (algebraMap A B)).map (algebraMap B D) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let φ₀ : B ⧸ I.map (algebraMap A B) →+* D ⧸ I.map (algebraMap A D) :=
    Ideal.quotientMap _ (algebraMap B D) (by rw [hmm]; exact Ideal.le_comap_map)
  let φ : (B ⧸ I.map (algebraMap A B)) →ₐ[A ⧸ I] D ⧸ I.map (algebraMap A D) :=
    { φ₀ with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact congrArg (Ideal.Quotient.mk _) (IsScalarTower.algebraMap_apply A B D c).symm }
  have hφ : ∀ b, φ (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (algebraMap B D b) := fun b => rfl
  have hun : ∀ b ∉ Q, IsUnit (φ (Ideal.Quotient.mk _ b)) := fun b hb => by
    rw [hφ]; exact (IsLocalization.map_units D (⟨b, hb⟩ : Q.primeCompl)).map _
  have hL : IsLocalizationLike φ := by
    refine ⟨fun d => ?_, fun c hc => ?_⟩
    · obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
      obtain ⟨⟨c, s⟩, e⟩ := IsLocalization.surj Q.primeCompl d
      exact ⟨Ideal.Quotient.mk _ c, Ideal.Quotient.mk _ s, hun s s.2, by rw [hφ, hφ, ← map_mul, e]⟩
    · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [hφ, Ideal.Quotient.eq_zero_iff_mem, hmm] at hc
      obtain ⟨t, ht, h4⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl D _ _).1 hc
      exact ⟨Ideal.Quotient.mk _ t, hun t ht, by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact h4⟩
  refine FlatnessAndRegularity.LocalFlatnessCriterion.flat_of_le_jacobson_of_flat_quotient A D D I ?_
    (FlatnessAndRegularity.LocalFlatnessCriterion.flat_quotient_smul_top_of_flat_quotient_map A D I (flat_of_forall_mem_trivialRelations fun l' f' => mem_trivialRelations_of_isLocalizationLike hL fun x hx => ?_))
    (injective_lift_of_forall_mem_trivialRelations f I hf (mem_trivialRelations_of_isLocalizationLike (isLocalizationLike_of_isLocalization (A := A) (D := D) Q.primeCompl) fun x hx =>
      ⟨_, (isUnit_algebraMap_atPrime_iff Q _).2 fun hm => hg (Q.mul_mem_right _ hm), hg₁ x ((hK x).2 hx)⟩))
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, hmm, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono (Ideal.map_comap_le.trans hPQ)
  · obtain ⟨n, hn⟩ := hgen l' f' x hx
    exact ⟨_, by
      rw [map_pow]; exact (hun (algebraMap A B a) fun hm => hg (Q.mul_mem_left _ hm)).pow n, hn⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatLocusOpen

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatLocusOpen
universe u

theorem flatLocus_isOpen : FlatLocusIsOpen.{u} := by
  intro A B _ _ _ _ _ z hz h
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have ho : IsOpen {Q : PrimeSpectrum B | Module.Flat A (Localization.AtPrime Q.asIdeal)} :=
    GeometricallyRegularFibers.NagataCriterion.isOpen_of_stableUnderGeneralization_of_exists_basicOpen _ (fun x y hxy hy => flat_of_forall_mem_trivialRelations fun l f =>
      mem_trivialRelations_of_isLocalizationLike (isLocalizationLike_of_isLocalization (A := A) (D := Localization.AtPrime x.asIdeal) x.asIdeal.primeCompl) fun v hv => by
        obtain ⟨u, h1, h2⟩ := exists_smul_mem_trivialRelations_of_flat_atPrime y.asIdeal hy hv
        exact ⟨u, (isUnit_algebraMap_atPrime_iff _ u).2 fun hm => h1 (hxy hm), h2⟩) fun x hx => by
      obtain ⟨g, h1, h2⟩ := exists_not_mem_forall_flat_localization_of_flat x.asIdeal hx
      exact ⟨g, h1, fun y hxy hg => h2 y.asIdeal hxy hg⟩
  obtain ⟨_, ⟨g, rfl⟩, h1, h2⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (a := ⟨z, hz⟩) (show _ ∈ {Q : PrimeSpectrum B | Module.Flat A (Localization.AtPrime Q.asIdeal)} from h) ho
  refine ⟨g, h1, flat_of_forall_mem_trivialRelations fun l f =>
    mem_trivialRelations_of_isLocalizationLike (isLocalizationLike_of_isLocalization (A := A) (D := Localization.Away g) (Submonoid.powers g)) fun v hv => ?_⟩
  have hr : g ∈ Ideal.radical ((trivialRelations f B).colon {v}) := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro Q ⟨hle, hQ⟩
    by_contra hg
    obtain ⟨u, h3, h4⟩ :=
      exists_smul_mem_trivialRelations_of_flat_atPrime Q (h2 (show (⟨Q, hQ⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen g from hg)) hv
    exact h3 (hle (Submodule.mem_colon_singleton.2 h4))
  obtain ⟨n, hn⟩ := hr
  exact ⟨g ^ n, IsLocalization.map_units (Localization.Away g) (⟨g ^ n, n, rfl⟩ : Submonoid.powers g),
    Submodule.mem_colon_singleton.1 hn⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
