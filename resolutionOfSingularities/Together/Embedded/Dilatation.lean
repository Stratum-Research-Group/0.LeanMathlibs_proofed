import Mathlib
import Desingularization.Statements
import Desingularization.CommutativeAlgebra.KrullDimAndTrdeg
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.SpanSingletonProduct

open IsLocalRing

universe u

namespace Together.Embedded

open Desingularization

variable {R : Type u} [CommRing R] {m : ℕ}

noncomputable def dilatationFrac (g : Fin m → R) (i₀ j : Fin m) : affineBlowupAlgebra g i₀ :=
  ⟨IsLocalization.mk' (Localization.Away (g i₀)) (g j) (⟨g i₀, Submonoid.mem_powers _⟩ : Submonoid.powers (g i₀)),
    Algebra.subset_adjoin ⟨j, rfl⟩⟩

def dilatationCenter (g : Fin m → R) (i₀ : Fin m) : Ideal R :=
  Ideal.span (g '' {j | j ≠ i₀})

noncomputable def dilatationIdeal (g : Fin m → R) (i₀ : Fin m) (p : Ideal R) : Ideal (affineBlowupAlgebra g i₀) :=
  (p.map (algebraMap R (Localization.Away (g i₀)))).comap (affineBlowupAlgebra g i₀).val

section Aux

variable (g : Fin m → R) (i₀ : Fin m)

theorem coe_dilatationFrac (j : Fin m) :
    (dilatationFrac g i₀ j : Localization.Away (g i₀)) =
      IsLocalization.mk' (Localization.Away (g i₀)) (g j) (⟨g i₀, Submonoid.mem_powers _⟩ : Submonoid.powers (g i₀)) :=
  rfl

theorem dilatationFrac_self : dilatationFrac g i₀ i₀ = 1 :=
  Subtype.ext (IsLocalization.mk'_self _ _)

theorem algebraMap_eq_mul_dilatationFrac (j : Fin m) :
    algebraMap R (affineBlowupAlgebra g i₀) (g j) =
      algebraMap R (affineBlowupAlgebra g i₀) (g i₀) * dilatationFrac g i₀ j := by
  apply Subtype.ext
  change algebraMap R (Localization.Away (g i₀)) (g j) =
    algebraMap R (Localization.Away (g i₀)) (g i₀) * (dilatationFrac g i₀ j : Localization.Away (g i₀))
  rw [coe_dilatationFrac, mul_comm]
  exact (IsLocalization.mk'_spec _ _ _).symm

theorem mem_dilatationIdeal_iff (p : Ideal R) (z : affineBlowupAlgebra g i₀) :
    z ∈ dilatationIdeal g i₀ p ↔ (z : Localization.Away (g i₀)) ∈ p.map (algebraMap R (Localization.Away (g i₀))) :=
  Iff.rfl

theorem dilatationFrac_mem (p : Ideal R) (hg : ∀ j, j ≠ i₀ → g j ∈ p) (j : Fin m) (hj : j ≠ i₀) :
    dilatationFrac g i₀ j ∈ dilatationIdeal g i₀ p := by
  rw [mem_dilatationIdeal_iff, coe_dilatationFrac, IsLocalization.mk'_eq_mul_mk'_one]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hg j hj))

theorem exists_sub_algebraMap_mem_span (z : affineBlowupAlgebra g i₀) :
    ∃ r : R, z - algebraMap R (affineBlowupAlgebra g i₀) r ∈ Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}) := by
  obtain ⟨z, hz⟩ := z
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j = i₀
    · subst hj
      refine ⟨1, ?_⟩
      have h1 : (⟨_, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : affineBlowupAlgebra g j) = dilatationFrac g j j := rfl
      rw [h1, dilatationFrac_self, map_one, sub_self]
      exact zero_mem _
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact Ideal.subset_span ⟨j, hj, rfl⟩
  | algebraMap r =>
    refine ⟨r, ?_⟩
    rw [show (⟨algebraMap R _ r, _⟩ : affineBlowupAlgebra g i₀) = algebraMap R _ r from rfl, sub_self]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    refine ⟨a + b, ?_⟩
    have : (⟨x + y, add_mem hx hy⟩ : affineBlowupAlgebra g i₀) - algebraMap R _ (a + b) =
        ((⟨x, hx⟩ : affineBlowupAlgebra g i₀) - algebraMap R _ a) +
          ((⟨y, hy⟩ : affineBlowupAlgebra g i₀) - algebraMap R _ b) := by
      rw [map_add]
      apply Subtype.ext
      simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_add]
      ring
    rw [this]
    exact add_mem ha hb
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, ha⟩ := ihx
    obtain ⟨b, hb⟩ := ihy
    refine ⟨a * b, ?_⟩
    have : (⟨x * y, mul_mem hx hy⟩ : affineBlowupAlgebra g i₀) - algebraMap R _ (a * b) =
        ((⟨x, hx⟩ : affineBlowupAlgebra g i₀) - algebraMap R _ a) * ⟨y, hy⟩ +
          algebraMap R _ a * ((⟨y, hy⟩ : affineBlowupAlgebra g i₀) - algebraMap R _ b) := by
      rw [map_mul]
      apply Subtype.ext
      simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)

theorem exists_algebraMap_eq_mul_of_mem_center (z : R) (hz : z ∈ dilatationCenter g i₀) :
    ∃ w ∈ Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}),
      algebraMap R (affineBlowupAlgebra g i₀) z = algebraMap R (affineBlowupAlgebra g i₀) (g i₀) * w := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨_, Ideal.subset_span ⟨j, hj, rfl⟩, algebraMap_eq_mul_dilatationFrac g i₀ j⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [map_add, hxa, hyb, mul_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨algebraMap R _ c * a, Ideal.mul_mem_left _ _ ha, ?_⟩
    rw [smul_eq_mul, map_mul, hxa]
    ring

theorem coe_algebraMap_affineBlowupAlgebra (r : R) :
    ((algebraMap R (affineBlowupAlgebra g i₀) r : affineBlowupAlgebra g i₀) : Localization.Away (g i₀)) =
      algebraMap R (Localization.Away (g i₀)) r :=
  rfl

theorem pow_mul_cancel (s : R) (N a : ℕ) (hgs : g i₀ = s ^ N) (ha : a = 0 ∨ 0 < N)
    {z w : affineBlowupAlgebra g i₀}
    (h : algebraMap R (affineBlowupAlgebra g i₀) s ^ a * z = algebraMap R (affineBlowupAlgebra g i₀) s ^ a * w) :
    z = w := by
  rcases ha with rfl | hN
  · simpa using h
  apply Subtype.ext
  have hu : IsUnit (algebraMap R (Localization.Away (g i₀)) s) := by
    have h0 : IsUnit (algebraMap R (Localization.Away (g i₀)) (g i₀)) :=
      IsLocalization.Away.algebraMap_isUnit (g i₀)
    have e : algebraMap R (Localization.Away (g i₀)) (g i₀) = algebraMap R (Localization.Away (g i₀)) s ^ N := by
      rw [← map_pow]; exact congrArg _ hgs
    rw [e] at h0
    exact (isUnit_pow_iff (Nat.pos_iff_ne_zero.mp hN)).mp h0
  have h' := congrArg (fun t : affineBlowupAlgebra g i₀ => (t : Localization.Away (g i₀))) h
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, coe_algebraMap_affineBlowupAlgebra] at h'
  exact (hu.pow a).mul_left_cancel h'

theorem algebraMap_eq_pow_of_eq (s : R) (N : ℕ) (hgs : g i₀ = s ^ N) :
    algebraMap R (affineBlowupAlgebra g i₀) (g i₀) = algebraMap R (affineBlowupAlgebra g i₀) s ^ N := by
  rw [← map_pow]
  exact congrArg _ hgs

end Aux

theorem comap_dilatationIdeal (g : Fin m → R) (i₀ : Fin m) (p : Ideal R) [p.IsPrime] (hp : g i₀ ∉ p) :
    (dilatationIdeal g i₀ p).comap (algebraMap R (affineBlowupAlgebra g i₀)) = p := by
  ext r
  rw [Ideal.mem_comap, mem_dilatationIdeal_iff, coe_algebraMap_affineBlowupAlgebra, ← Ideal.mem_comap]
  change r ∈ (p.map (algebraMap R (Localization.Away (g i₀)))).under R ↔ r ∈ p
  rw [IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (g i₀)) _ ‹_›
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hp)]

theorem dilatation_quotient_surjective (g : Fin m → R) (i₀ : Fin m) (p : Ideal R)
    (hg : ∀ j, j ≠ i₀ → g j ∈ p) :
    Function.Surjective ((Ideal.Quotient.mk (dilatationIdeal g i₀ p)).comp
      (algebraMap R (affineBlowupAlgebra g i₀))) := by
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_span g i₀ z
  refine ⟨r, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq]
  have hle : Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}) ≤ dilatationIdeal g i₀ p := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact dilatationFrac_mem g i₀ p hg j hj
  rw [← neg_mem_iff, neg_sub]
  exact hle hr

noncomputable def dilatationQuotientEquiv (g : Fin m → R) (i₀ : Fin m) (p : Ideal R) [p.IsPrime]
    (hp : g i₀ ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p) :
    R ⧸ p ≃+* affineBlowupAlgebra g i₀ ⧸ dilatationIdeal g i₀ p :=
  (Ideal.quotEquivOfEq (by
      rw [← RingHom.comap_ker, Ideal.mk_ker, comap_dilatationIdeal g i₀ p hp])).trans
    (RingHom.quotientKerEquivOfSurjective (dilatation_quotient_surjective g i₀ p hg))

theorem exists_algebraMap_eq_pow_mul (g : Fin m → R) (i₀ : Fin m) (s : R) (N k : ℕ) (hgs : g i₀ = s ^ N)
    (hkN : k ≤ N) (r : R) (hr : s ^ k * r ∈ dilatationCenter g i₀) :
    ∃ w ∈ Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}),
      algebraMap R (affineBlowupAlgebra g i₀) r = algebraMap R (affineBlowupAlgebra g i₀) s ^ (N - k) * w ∧
      algebraMap R (affineBlowupAlgebra g i₀) (s ^ k * r) = algebraMap R (affineBlowupAlgebra g i₀) (g i₀) * w := by
  obtain ⟨w, hw, hrw⟩ := exists_algebraMap_eq_mul_of_mem_center g i₀ _ hr
  refine ⟨w, hw, ?_, hrw⟩
  apply pow_mul_cancel g i₀ s N k hgs ((Nat.eq_zero_or_pos k).imp id (fun h => lt_of_lt_of_le h hkN))
  have h1 : algebraMap R (affineBlowupAlgebra g i₀) s ^ k * (algebraMap R (affineBlowupAlgebra g i₀) s ^ (N - k) * w) =
      algebraMap R (affineBlowupAlgebra g i₀) (g i₀) * w := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hkN, algebraMap_eq_pow_of_eq g i₀ s N hgs]
  rw [h1, ← hrw, map_mul, map_pow]

theorem dilatationIdeal_eq_span (g : Fin m → R) (i₀ : Fin m) (s : R) (N k : ℕ) (p : Ideal R) [p.IsPrime]
    (hgs : g i₀ = s ^ N) (hsp : s ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p)
    (hk : ∀ r ∈ p, s ^ k * r ∈ dilatationCenter g i₀) (hkN : k ≤ N) :
    dilatationIdeal g i₀ p = Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}) := by
  have hle : Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}) ≤ dilatationIdeal g i₀ p := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact dilatationFrac_mem g i₀ p hg j hj
  refine le_antisymm (fun z hz => ?_) hle
  obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_span g i₀ z
  have hrp : r ∈ p := by
    have h1 : algebraMap R (affineBlowupAlgebra g i₀) r ∈ dilatationIdeal g i₀ p := by
      have := sub_mem hz (hle hr)
      rwa [sub_sub_cancel] at this
    have hg0 : g i₀ ∉ p := by
      rw [hgs]
      exact fun h => hsp (‹p.IsPrime›.mem_of_pow_mem N h)
    rw [← comap_dilatationIdeal g i₀ p hg0]
    exact h1
  obtain ⟨w, hw, hrw, -⟩ := exists_algebraMap_eq_pow_mul g i₀ s N k hgs hkN r (hk r hrp)
  have : z = (z - algebraMap R (affineBlowupAlgebra g i₀) r) + algebraMap R _ s ^ (N - k) * w := by
    rw [← hrw, sub_add_cancel]
  rw [this]
  exact add_mem hr (Ideal.mul_mem_left _ _ hw)

theorem exists_eq_pow_mul_of_mem_dilatation (g : Fin m → R) (i₀ : Fin m) (s : R) (N k : ℕ) (p : Ideal R)
    (hgs : g i₀ = s ^ N) (hk : ∀ r ∈ p, s ^ k * r ∈ dilatationCenter g i₀) (hkN : k ≤ N) (r : R) (hr : r ∈ p) :
    ∃ w ∈ dilatationIdeal g i₀ p,
      algebraMap R (affineBlowupAlgebra g i₀) r = algebraMap R (affineBlowupAlgebra g i₀) s ^ (N - k) * w := by
  obtain ⟨w, -, hrw, hw⟩ := exists_algebraMap_eq_pow_mul g i₀ s N k hgs hkN r (hk r hr)
  refine ⟨w, ?_, hrw⟩
  have hL := congrArg (fun t : affineBlowupAlgebra g i₀ => (t : Localization.Away (g i₀))) hw
  simp only [Subalgebra.coe_mul, coe_algebraMap_affineBlowupAlgebra] at hL
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g i₀)) (g i₀)
  rw [mem_dilatationIdeal_iff]
  have : (w : Localization.Away (g i₀)) = ↑u⁻¹ * algebraMap R _ (s ^ k * r) := by
    rw [hL, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ hr))

theorem dilatationFrac_eq_pow_mul_sq (g : Fin m → R) (i₀ : Fin m) (s : R) (N k h : ℕ) (p : Ideal R) [p.IsPrime]
    (hgs : g i₀ = s ^ N) (hsp : s ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p)
    (hk : ∀ r ∈ p, s ^ k * r ∈ dilatationCenter g i₀) (hN : k + h ≤ N) (j : Fin m)
    (ht : s ^ h * g j ∈ p * dilatationCenter g i₀) :
    ∃ w ∈ dilatationIdeal g i₀ p ^ 2,
      dilatationFrac g i₀ j = algebraMap R (affineBlowupAlgebra g i₀) s ^ (N - k - h) * w := by
  have hkN : k ≤ N := by omega
  have hle : Ideal.span (dilatationFrac g i₀ '' {j | j ≠ i₀}) ≤ dilatationIdeal g i₀ p := by
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact dilatationFrac_mem g i₀ p hg j hj
  have key : ∀ t ∈ p * dilatationCenter g i₀, ∃ w ∈ dilatationIdeal g i₀ p ^ 2,
      algebraMap R (affineBlowupAlgebra g i₀) t = algebraMap R (affineBlowupAlgebra g i₀) s ^ (N + (N - k)) * w := by
    intro t ht
    refine Submodule.mul_induction_on ht (fun π hπ z hz => ?_) (fun x y hx hy => ?_)
    · obtain ⟨w₁, hw₁, hπw, -⟩ := exists_algebraMap_eq_pow_mul g i₀ s N k hgs hkN π (hk π hπ)
      obtain ⟨w₂, hw₂, hzw⟩ := exists_algebraMap_eq_mul_of_mem_center g i₀ z hz
      refine ⟨w₁ * w₂, ?_, ?_⟩
      · rw [pow_two]
        exact Ideal.mul_mem_mul (hle hw₁) (hle hw₂)
      · rw [map_mul, hπw, hzw, algebraMap_eq_pow_of_eq g i₀ s N hgs, pow_add]
        ring
    · obtain ⟨a, ha, hxa⟩ := hx
      obtain ⟨b, hb, hyb⟩ := hy
      exact ⟨a + b, add_mem ha hb, by rw [map_add, hxa, hyb, mul_add]⟩
  obtain ⟨w, hw, htw⟩ := key _ ht
  refine ⟨w, hw, ?_⟩
  apply pow_mul_cancel g i₀ s N (h + N) hgs (by omega)
  have e : h + N + (N - k - h) = N + (N - k) := by omega
  rw [← mul_assoc, ← pow_add, e, ← htw, map_mul, map_pow, algebraMap_eq_mul_dilatationFrac g i₀ j,
    algebraMap_eq_pow_of_eq g i₀ s N hgs, pow_add]
  ring

theorem map_dilatationIdeal_atPrime (g : Fin m → R) (i₀ : Fin m) (s : R) (N k h : ℕ) (p : Ideal R) [p.IsPrime]
    (Y : Finset (Fin m)) (hgs : g i₀ = s ^ N) (hsp : s ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p)
    (hk : ∀ r ∈ p, s ^ k * r ∈ dilatationCenter g i₀) (hY : i₀ ∉ Y)
    (ht : ∀ j, j ≠ i₀ → j ∉ Y → s ^ h * g j ∈ p * dilatationCenter g i₀) (hN : k + h < N)
    (q' : Ideal (affineBlowupAlgebra g i₀)) [q'.IsPrime] (hpq : dilatationIdeal g i₀ p ≤ q')
    (hsq : algebraMap R (affineBlowupAlgebra g i₀) s ∈ q') :
    (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) =
      Ideal.span ((fun j => algebraMap _ (Localization.AtPrime q') (dilatationFrac g i₀ j)) '' (Y : Set (Fin m))) := by
  have hp' := dilatationIdeal_eq_span g i₀ s N k p hgs hsp hg hk (by omega)
  have hspan : (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) =
      Ideal.span ((fun j => algebraMap _ (Localization.AtPrime q') (dilatationFrac g i₀ j)) '' {j | j ≠ i₀}) := by
    rw [hp', Ideal.map_span, Set.image_image]
  apply le_antisymm
  · apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal (Localization.AtPrime q'))
    · rw [hspan]
      exact Submodule.fg_span (Set.toFinite _)
    · rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    · conv_lhs => rw [hspan]
      rw [Ideal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      by_cases hjY : j ∈ Y
      · exact Submodule.mem_sup_left (Ideal.subset_span ⟨j, Finset.mem_coe.mpr hjY, rfl⟩)
      · apply Submodule.mem_sup_right
        obtain ⟨w, hw, hjw⟩ := dilatationFrac_eq_pow_mul_sq g i₀ s N k h p hgs hsp hg hk hN.le j (ht j hj hjY)
        simp only
        rw [hjw, map_mul, map_pow]
        have hw' : algebraMap _ (Localization.AtPrime q') w ∈
            (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) :=
          Ideal.mem_map_of_mem _ (Ideal.pow_le_self two_ne_zero hw)
        have hσ : algebraMap _ (Localization.AtPrime q') (algebraMap R (affineBlowupAlgebra g i₀) s) ^ (N - k - h) ∈
            maximalIdeal (Localization.AtPrime q') :=
          Ideal.pow_mem_of_mem _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ q' _).mpr hsq) _ (by omega)
        exact Submodule.smul_mem_smul hσ hw'
  · rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact Ideal.mem_map_of_mem _ (dilatationFrac_mem g i₀ p hg j (fun h => hY (h ▸ Finset.mem_coe.mp hj)))

theorem range_finAppend {α : Type*} {a b : ℕ} (x : Fin a → α) (y : Fin b → α) :
    Set.range (Fin.append x y) = Set.range x ∪ Set.range y := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => simp
    | right i => simp
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd b i, by simp⟩
    · exact ⟨Fin.natAdd a i, by simp⟩

theorem isNoetherianRing_affineBlowupAlgebra [IsNoetherianRing R] (g : Fin m → R) (i₀ : Fin m) :
    IsNoetherianRing (affineBlowupAlgebra g i₀) := by
  have hfg : (affineBlowupAlgebra g i₀).FG :=
    ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : Algebra.FiniteType R (affineBlowupAlgebra g i₀) := (Subalgebra.fg_iff_finiteType _).mp hfg
  exact Algebra.FiniteType.isNoetherianRing R _

theorem isLocalization_away_affineBlowupAlgebra (g : Fin m → R) (i₀ : Fin m) :
    IsLocalization (Submonoid.powers (algebraMap R (affineBlowupAlgebra g i₀) (g i₀)))
      (Localization.Away (g i₀)) := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    show IsUnit (algebraMap (affineBlowupAlgebra g i₀) (Localization.Away (g i₀))
      (algebraMap R (affineBlowupAlgebra g i₀) (g i₀) ^ n))
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g i₀)) (g i₀)).pow n
  · intro z
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers (g i₀)) z
    refine ⟨⟨algebraMap R _ a, ⟨algebraMap R _ (g i₀ ^ n), n, (map_pow _ _ _).symm⟩⟩, ?_⟩
    exact hz
  · intro a b hab
    exact ⟨1, by rw [Subtype.ext hab]⟩

theorem height_dilatationIdeal (g : Fin m → R) (i₀ : Fin m) (p : Ideal R) [p.IsPrime] (hg0 : g i₀ ∉ p) :
    (dilatationIdeal g i₀ p).IsPrime ∧ (dilatationIdeal g i₀ p).height = p.height := by
  have disj0 : Disjoint (Submonoid.powers (g i₀) : Set R) p :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hg0
  haveI : (p.map (algebraMap R (Localization.Away (g i₀)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (g i₀)) _ p ‹_› disj0
  haveI hpr : (dilatationIdeal g i₀ p).IsPrime := by
    unfold dilatationIdeal
    infer_instance
  refine ⟨hpr, ?_⟩
  haveI := isLocalization_away_affineBlowupAlgebra g i₀
  have hd : Disjoint (Submonoid.powers (algebraMap R (affineBlowupAlgebra g i₀) (g i₀)) :
      Set (affineBlowupAlgebra g i₀)) (dilatationIdeal g i₀ p) := by
    refine (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr ?_
    intro hmem
    apply hg0
    rw [← comap_dilatationIdeal g i₀ p hg0]
    exact hmem
  have hmap : (dilatationIdeal g i₀ p).map (algebraMap (affineBlowupAlgebra g i₀) (Localization.Away (g i₀))) =
      p.map (algebraMap R (Localization.Away (g i₀))) := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr (fun z hz => hz)
    · rw [IsScalarTower.algebraMap_eq R (affineBlowupAlgebra g i₀) (Localization.Away (g i₀)), ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr (comap_dilatationIdeal g i₀ p hg0).ge)
  rw [← IsLocalization.height_map_of_disjoint (S := Localization.Away (g i₀)) _ _ hd, hmap,
    IsLocalization.height_map_of_disjoint (Submonoid.powers (g i₀)) p disj0]

theorem dilatation_isRegularSystemOfParameters [IsNoetherianRing R] (g : Fin m → R) (i₀ : Fin m) (s : R)
    (N k h : ℕ) (p : Ideal R) [p.IsPrime] (Y : Finset (Fin m)) (hgs : g i₀ = s ^ N) (hsp : s ∉ p)
    (hg : ∀ j, j ≠ i₀ → g j ∈ p) (hk : ∀ r ∈ p, s ^ k * r ∈ dilatationCenter g i₀) (hY : i₀ ∉ Y)
    (ht : ∀ j, j ≠ i₀ → j ∉ Y → s ^ h * g j ∈ p * dilatationCenter g i₀) (hN : k + h < N)
    (hYp : (Y.card : ℕ∞) ≤ p.height)
    (q' : Ideal (affineBlowupAlgebra g i₀)) [q'.IsPrime] (hpq : dilatationIdeal g i₀ p ≤ q')
    (hsq : algebraMap R (affineBlowupAlgebra g i₀) s ∈ q')
    (B : Type u) [CommRing B] [IsLocalRing B] (φ : Localization.AtPrime q' →+* B) (hφ : Function.Surjective φ)
    (hφker : RingHom.ker φ = (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')))
    {e : ℕ} (x : Fin e → Localization.AtPrime q') (hx : IsRegularSystemOfParameters B e (fun i => φ (x i))) :
    IsRegularLocalRing (Localization.AtPrime q') ∧
      IsRegularSystemOfParameters (Localization.AtPrime q') (e + Y.card)
        (Fin.append x (fun j => algebraMap _ (Localization.AtPrime q') (dilatationFrac g i₀ (Y.orderEmbOfFin rfl j)))) := by
  classical
  haveI := isNoetherianRing_affineBlowupAlgebra g i₀
  have hg0 : g i₀ ∉ p := by
    rw [hgs]
    exact fun h => hsp (‹p.IsPrime›.mem_of_pow_mem N h)
  obtain ⟨hp'prime, hp'h⟩ := height_dilatationIdeal g i₀ p hg0
  set P := (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) with hPdef
  set yfam : Fin Y.card → Localization.AtPrime q' :=
    fun j => algebraMap _ (Localization.AtPrime q') (dilatationFrac g i₀ (Y.orderEmbOfFin rfl j)) with hyfam
  have hL4 := map_dilatationIdeal_atPrime g i₀ s N k h p Y hgs hsp hg hk hY ht hN q' hpq hsq
  have hP : P = Ideal.span (Set.range yfam) := by
    rw [hPdef, hL4]
    congr 1
    rw [hyfam, show (fun j : Fin Y.card => algebraMap _ (Localization.AtPrime q')
        (dilatationFrac g i₀ (Y.orderEmbOfFin rfl j))) =
        (fun j => algebraMap _ (Localization.AtPrime q') (dilatationFrac g i₀ j)) ∘ (Y.orderEmbOfFin rfl) from rfl,
      Set.range_comp, Finset.range_orderEmbOfFin]
  have hker_le : RingHom.ker φ ≤ maximalIdeal (Localization.AtPrime q') :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top φ)

  have hnu : ∀ a, a ∈ maximalIdeal (Localization.AtPrime q') → φ a ∈ maximalIdeal B := by
    intro a ha
    by_contra hn
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
    obtain ⟨b, hb⟩ := hφ (↑hn.unit⁻¹)
    have h1 : a * b - 1 ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, RingHom.map_sub, map_mul, hb, map_one, IsUnit.mul_val_inv, sub_self]
    have h2 : a * b ∈ maximalIdeal (Localization.AtPrime q') := Ideal.mul_mem_right _ _ ha
    have h3 : (1 : Localization.AtPrime q') ∈ maximalIdeal (Localization.AtPrime q') := by
      simpa using sub_mem h2 (hker_le h1)
    exact (maximalIdeal.isMaximal (Localization.AtPrime q')).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  have hmax : maximalIdeal (Localization.AtPrime q') = Ideal.span (Set.range x) ⊔ P := by
    apply le_antisymm
    · intro a ha
      have h1 : φ a ∈ (Ideal.span (Set.range x)).map φ := by
        rw [Ideal.map_span, ← Set.range_comp]
        have := hnu a ha
        rw [← hx.1] at this
        exact this
      have h2 := Ideal.mem_comap.mpr h1
      rw [Ideal.comap_map_of_surjective _ hφ, ← RingHom.ker_eq_comap_bot, hφker] at h2
      exact h2
    · apply sup_le
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        show x i ∈ maximalIdeal _
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hn
        have h1 : φ (x i) ∈ maximalIdeal B := by
          rw [← hx.1]
          exact Ideal.subset_span ⟨i, rfl⟩
        exact (IsLocalRing.mem_maximalIdeal _).mp h1 (hn.map φ)
      · rw [← hφker]
        exact hker_le
  have hmax2 : maximalIdeal (Localization.AtPrime q') = Ideal.span (Set.range (Fin.append x yfam)) := by
    rw [range_finAppend, Ideal.span_union, ← hP, hmax]
  have hfr : Submodule.spanFinrank (maximalIdeal (Localization.AtPrime q')) ≤ e + Y.card := by
    have h1 : (Submodule.spanFinrank (maximalIdeal (Localization.AtPrime q')) : ℕ∞) ≤ ((e + Y.card : ℕ) : ℕ∞) := by
      rw [hmax2]
      refine (Submodule.spanFinrank_span_le_encard _).trans ?_
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simp [Set.encard_univ]
    exact_mod_cast h1

  haveI : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q'.primeCompl _ _ hp'prime
    (Set.disjoint_left.mpr fun a ha hb => ha (hpq hb))
  have hPh : P.height = p.height := by
    rw [hPdef, IsLocalization.height_map_of_disjoint q'.primeCompl _
      (Set.disjoint_left.mpr fun a ha hb => ha (hpq hb)), hp'h]
  have hdimB : ringKrullDim (Localization.AtPrime q' ⧸ P) = ringKrullDim B :=
    ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hφker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ))
  have hadd := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.height_add_ringKrullDim_quotient_le P
  rw [hdimB, ← hx.2, hPh] at hadd
  have hdim : ((e + Y.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime q') := by
    calc ((e + Y.card : ℕ) : WithBot ℕ∞) = ((Y.card : ℕ∞) : WithBot ℕ∞) + (e : WithBot ℕ∞) := by
          push_cast; rw [add_comm]
      _ ≤ (p.height : WithBot ℕ∞) + (e : WithBot ℕ∞) := add_le_add (WithBot.coe_le_coe.mpr hYp) le_rfl
      _ ≤ _ := hadd
  have hreg : IsRegularLocalRing (Localization.AtPrime q') := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    exact le_trans (by exact_mod_cast hfr) hdim
  refine ⟨hreg, hmax2.symm, le_antisymm hdim ?_⟩
  exact (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast hfr)

set_option maxHeartbeats 1000000 in

theorem dilatation_local [IsNoetherianRing R] (g : Fin m → R) (i₀ : Fin m) (s : R)
    (N k h : ℕ) (p : Ideal R) [p.IsPrime] (Y : Finset (Fin m)) (hgs : g i₀ = s ^ N) (hsp : s ∉ p)
    (hg : ∀ j, j ≠ i₀ → g j ∈ p) (hk : ∀ r ∈ p, s ^ k * r ∈ dilatationCenter g i₀) (hY : i₀ ∉ Y)
    (ht : ∀ j, j ≠ i₀ → j ∉ Y → s ^ h * g j ∈ p * dilatationCenter g i₀) (hN : k + h < N)
    (hYp : (Y.card : ℕ∞) ≤ p.height)
    (q' : Ideal (affineBlowupAlgebra g i₀)) [q'.IsPrime] (hpq : dilatationIdeal g i₀ p ≤ q')
    (hsq : algebraMap R (affineBlowupAlgebra g i₀) s ∈ q')
    (B : Type u) [CommRing B] [IsLocalRing B] (φ : Localization.AtPrime q' →+* B) (hφ : Function.Surjective φ)
    (hφker : RingHom.ker φ = (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')))
    {e : ℕ} (x : Fin e → R)
    (hx : IsRegularSystemOfParameters B e (fun i => φ (algebraMap R (Localization.AtPrime q') (x i))))
    (a : Fin e → ℕ) (u₀ d₀ : R) (hu₀ : algebraMap R (affineBlowupAlgebra g i₀) u₀ ∉ q')
    (hd₀ : algebraMap R (affineBlowupAlgebra g i₀) d₀ ∉ q') (hs : d₀ * s - u₀ * ∏ i, x i ^ a i ∈ p)
    (H : ℕ) (hH : H + k < N)
    {r : ℕ} (ε : Fin r → R) (b : Fin r → Fin e → ℕ) (ι : Fin r → Fin e) (hι : Function.Injective ι)
    (hιa : ∀ l, a (ι l) = 0) (hb : ∀ l i, b l i ≤ H * a i) (uε dε : Fin r → R)
    (huε : ∀ l, algebraMap R (affineBlowupAlgebra g i₀) (uε l) ∉ q')
    (hdε : ∀ l, algebraMap R (affineBlowupAlgebra g i₀) (dε l) ∉ q')
    (hε : ∀ l, dε l * ε l - uε l * (∏ i, x i ^ b l i) * x (ι l) ∈ p)
    {r₀ : ℕ} (ε₀ : Fin r₀ → R) (b₀ : Fin r₀ → Fin e → ℕ) (hb₀ : ∀ l i, b₀ l i ≤ H * a i) (uε₀ dε₀ : Fin r₀ → R)
    (huε₀ : ∀ l, algebraMap R (affineBlowupAlgebra g i₀) (uε₀ l) ∉ q')
    (hdε₀ : ∀ l, algebraMap R (affineBlowupAlgebra g i₀) (dε₀ l) ∉ q')
    (hε₀ : ∀ l, dε₀ l * ε₀ l - uε₀ l * ∏ i, x i ^ b₀ l i ∈ p) :
    ∃ x' : Fin e → Localization.AtPrime q',
      (∀ i, x' i - algebraMap R _ (x i) ∈ (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q'))) ∧
      (∀ i, i ∉ Set.range ι → x' i = algebraMap R _ (x i)) ∧
      IsRegularLocalRing (Localization.AtPrime q') ∧
      IsRegularSystemOfParameters (Localization.AtPrime q') (e + Y.card)
        (Fin.append x' (fun j => algebraMap _ (Localization.AtPrime q') (dilatationFrac g i₀ (Y.orderEmbOfFin rfl j)))) ∧
      (∃ v : (Localization.AtPrime q')ˣ, algebraMap R _ s = v * ∏ i, x' i ^ a i) ∧
      (∀ l, ∃ v : (Localization.AtPrime q')ˣ, algebraMap R _ (ε l) = v * (∏ i, x' i ^ b l i) * x' (ι l)) ∧
      (∀ l, ∃ v : (Localization.AtPrime q')ˣ, algebraMap R _ (ε₀ l) = v * ∏ i, x' i ^ b₀ l i) := by
  classical
  have hkN : k ≤ N := by omega
  have hHN : H ≤ N - k := by omega
  obtain ⟨X, hX⟩ : ∃ X : Fin e → Localization.AtPrime q',
      ∀ i, X i = algebraMap R (Localization.AtPrime q') (x i) := ⟨_, fun _ => rfl⟩

  have hunit : ∀ t : R, algebraMap R (affineBlowupAlgebra g i₀) t ∉ q' →
      IsUnit (algebraMap R (Localization.AtPrime q') t) := by
    intro t ht
    rw [IsScalarTower.algebraMap_apply R (affineBlowupAlgebra g i₀) (Localization.AtPrime q')]
    exact IsLocalization.map_units _ (⟨_, ht⟩ : q'.primeCompl)
  have hPmax : (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) ≤
      maximalIdeal (Localization.AtPrime q') := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hpq
  have unit_add : ∀ c d : Localization.AtPrime q', IsUnit c → d ∈ maximalIdeal (Localization.AtPrime q') →
      IsUnit (c + d) := by
    intro c d hc hd
    by_contra hn
    have h1 : c + d ∈ maximalIdeal (Localization.AtPrime q') := (IsLocalRing.mem_maximalIdeal _).mpr hn
    have h2 : c ∈ maximalIdeal (Localization.AtPrime q') := by simpa using sub_mem h1 hd
    exact (IsLocalRing.mem_maximalIdeal _).mp h2 hc

  have hpow : ∀ t ∈ p, ∃ w ∈ (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')),
      algebraMap R (Localization.AtPrime q') t = algebraMap R (Localization.AtPrime q') s ^ (N - k) * w := by
    intro t ht
    obtain ⟨w, hw, htw⟩ := exists_eq_pow_mul_of_mem_dilatation g i₀ s N k p hgs hk hkN t ht
    refine ⟨algebraMap _ (Localization.AtPrime q') w, Ideal.mem_map_of_mem _ hw, ?_⟩
    rw [IsScalarTower.algebraMap_apply R (affineBlowupAlgebra g i₀) (Localization.AtPrime q') t, htw, map_mul,
      map_pow, ← IsScalarTower.algebraMap_apply]
  obtain ⟨σ, hσ⟩ : ∃ σ : Localization.AtPrime q', σ = algebraMap R (Localization.AtPrime q') s := ⟨_, rfl⟩
  rw [← hσ] at hpow

  obtain ⟨w₀, hw₀, hs₀⟩ := hpow _ hs
  simp only [map_sub, map_mul, map_prod, map_pow, ← hX, ← hσ] at hs₀
  have hNk : N - k = (N - k - 1) + 1 := by omega
  have hbr : IsUnit (algebraMap R (Localization.AtPrime q') d₀ + -(σ ^ (N - k - 1) * w₀)) :=
    unit_add _ _ (hunit d₀ hd₀) (neg_mem (Ideal.mul_mem_left _ _ (hPmax hw₀)))
  obtain ⟨v, hv⟩ : ∃ v : (Localization.AtPrime q')ˣ, σ = v * ∏ i, X i ^ a i := by
    refine ⟨hbr.unit⁻¹ * (hunit u₀ hu₀).unit, ?_⟩
    have hI := IsUnit.val_inv_mul hbr
    rw [Units.val_mul, IsUnit.unit_spec]
    rw [hNk, pow_succ] at hs₀
    linear_combination (-σ) * hI + ↑hbr.unit⁻¹ * hs₀

  have hεw : ∀ l, ∃ w ∈ (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')),
      algebraMap R (Localization.AtPrime q') (dε l * ε l - uε l * (∏ i, x i ^ b l i) * x (ι l)) =
        σ ^ (N - k) * w := fun l => hpow _ (hε l)
  choose wε hwε hεeq using hεw
  have hε₀w : ∀ l, ∃ w ∈ (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')),
      algebraMap R (Localization.AtPrime q') (dε₀ l * ε₀ l - uε₀ l * ∏ i, x i ^ b₀ l i) =
        σ ^ (N - k) * w := fun l => hpow _ (hε₀ l)
  choose wε₀ hwε₀ hε₀eq using hε₀w

  have hfac : ∀ c : Fin e → ℕ, (∀ i, c i ≤ H * a i) →
      σ ^ (N - k) = ↑(v ^ (N - k)) * (∏ i, X i ^ c i) * ∏ i, X i ^ (a i * (N - k) - c i) := by
    intro c hc
    rw [hv, mul_pow, ← Finset.prod_pow, Units.val_pow_eq_pow_val, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hle : c i ≤ a i * (N - k) := (hc i).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hHN)
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
  obtain ⟨corr, hcorr⟩ : ∃ corr : Fin r → Localization.AtPrime q', ∀ l, corr l =
      ↑(hunit (uε l) (huε l)).unit⁻¹ * ↑(v ^ (N - k)) * (∏ i, X i ^ (a i * (N - k) - b l i)) * wε l :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x', hx'def⟩ : ∃ x' : Fin e → Localization.AtPrime q',
      ∀ i, x' i = X i + ∑ l, if ι l = i then corr l else 0 := ⟨_, fun _ => rfl⟩
  have hcorrP : ∀ l, corr l ∈ (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) :=
    fun l => by rw [hcorr]; exact Ideal.mul_mem_left _ _ (hwε l)
  have hx'P : ∀ i, x' i - X i ∈ (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) := by
    intro i
    rw [hx'def, add_sub_cancel_left]
    refine Ideal.sum_mem _ (fun l _ => ?_)
    split_ifs
    · exact hcorrP l
    · exact zero_mem _
  have hx'off : ∀ i, i ∉ Set.range ι → x' i = X i := by
    intro i hi
    rw [hx'def, Finset.sum_eq_zero, add_zero]
    intro l _
    rw [if_neg (fun h => hi ⟨l, h⟩)]
  have hx'on : ∀ l, x' (ι l) = X (ι l) + corr l := by
    intro l
    rw [hx'def, Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · intro l' _ hl'
      rw [if_neg (fun h => hl' (hι h))]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  have hF4 : ∀ c : Fin e → ℕ, (∀ l, c (ι l) = 0) → ∏ i, x' i ^ c i = ∏ i, X i ^ c i := by
    intro c hc
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨l, rfl⟩ := hi
      rw [hc l, pow_zero, pow_zero]
    · rw [hx'off i hi]
  have hbι : ∀ l l', b l (ι l') = 0 := fun l l' => by
    have := hb l (ι l'); rw [hιa l', mul_zero] at this; omega
  have hb₀ι : ∀ l l', b₀ l (ι l') = 0 := fun l l' => by
    have := hb₀ l (ι l'); rw [hιa l', mul_zero] at this; omega

  have hxB : IsRegularSystemOfParameters B e (fun i => φ (x' i)) := by
    have : (fun i => φ (x' i)) = (fun i => φ (algebraMap R (Localization.AtPrime q') (x i))) := by
      funext i
      rw [← sub_eq_zero, ← RingHom.map_sub, ← RingHom.mem_ker, hφker, ← hX]
      exact hx'P i
    rw [this]
    exact hx
  obtain ⟨hreg, hrsop⟩ := dilatation_isRegularSystemOfParameters g i₀ s N k h p Y hgs hsp hg hk hY ht hN hYp q' hpq
    hsq B φ hφ hφker x' hxB
  refine ⟨x', fun i => by rw [← hX]; exact hx'P i, fun i hi => by rw [← hX]; exact hx'off i hi, hreg, hrsop,
    ⟨v, ?_⟩, fun l => ?_, fun l => ?_⟩
  · rw [hF4 a hιa, ← hσ]
    exact hv
  ·
    refine ⟨(hunit (dε l) (hdε l)).unit⁻¹ * (hunit (uε l) (huε l)).unit, ?_⟩
    rw [hF4 (b l) (hbι l), hx'on l, hcorr l]
    have e1 := hεeq l
    simp only [map_sub, map_mul, map_prod, map_pow, ← hX] at e1
    rw [hfac (b l) (hb l)] at e1
    have hD := IsUnit.val_inv_mul (hunit (dε l) (hdε l))
    have hU := IsUnit.mul_val_inv (hunit (uε l) (huε l))
    rw [Units.val_mul, IsUnit.unit_spec]
    linear_combination (-(algebraMap R (Localization.AtPrime q') (ε l))) * hD +
      ↑(hunit (dε l) (hdε l)).unit⁻¹ * e1 -
      ↑(hunit (dε l) (hdε l)).unit⁻¹ * ↑(v ^ (N - k)) * (∏ i, X i ^ b l i) *
        (∏ i, X i ^ (a i * (N - k) - b l i)) * wε l * hU
  ·
    have hbr₀ : IsUnit (algebraMap R (Localization.AtPrime q') (uε₀ l) + ↑(v ^ (N - k)) *
        (∏ i, X i ^ (a i * (N - k) - b₀ l i)) * wε₀ l) :=
      unit_add _ _ (hunit _ (huε₀ l)) (Ideal.mul_mem_left _ _ (hPmax (hwε₀ l)))
    refine ⟨(hunit (dε₀ l) (hdε₀ l)).unit⁻¹ * hbr₀.unit, ?_⟩
    rw [hF4 (b₀ l) (hb₀ι l)]
    have e1 := hε₀eq l
    simp only [map_sub, map_mul, map_prod, map_pow, ← hX] at e1
    rw [hfac (b₀ l) (hb₀ l)] at e1
    have hD := IsUnit.val_inv_mul (hunit (dε₀ l) (hdε₀ l))
    rw [Units.val_mul, IsUnit.unit_spec]
    linear_combination (-(algebraMap R (Localization.AtPrime q') (ε₀ l))) * hD +
      ↑(hunit (dε₀ l) (hdε₀ l)).unit⁻¹ * e1

theorem radical_span_prod_pow_eq_span_prod {A : Type u} [CommRing A] [IsRegularLocalRing A] {n : ℕ}
    (z : Fin n → A) (hz : IsRegularSystemOfParameters A n z) (a : Fin n → ℕ) :
    (Ideal.span {∏ i, z i ^ a i}).radical = Ideal.span {∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), z i} := by
  classical
  have hprod : ∏ i ∈ Finset.univ.filter (fun i => a i ≠ 0), z i ^ a i = ∏ i, z i ^ a i :=
    Finset.prod_filter_of_ne (fun i _ h ha => h (by rw [ha, pow_zero]))
  have hp : ∀ i ∈ Finset.univ.filter (fun i => a i ≠ 0), (Ideal.span {z i}).IsPrime := fun i _ =>
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isPrime_span_singleton_of_isRegularSystemOfParameters
      hz i
  have hdvd : ∀ i ∈ Finset.univ.filter (fun i => a i ≠ 0), ∀ j ∈ Finset.univ.filter (fun i => a i ≠ 0), i ≠ j →
      z j ∉ Ideal.span {z i} := fun i _ j _ hij =>
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.not_mem_span_singleton_of_isRegularSystemOfParameters
      hz hij.symm
  have hrad := Desingularization.LogResolution.CharZeroEmbeddedResolution.isRadical_span_singleton_prod_finset z
    (Finset.univ.filter (fun i => a i ≠ 0)) hp hdvd
  apply le_antisymm
  · rw [hrad.radical_le_iff, Ideal.span_singleton_le_span_singleton, ← hprod]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => dvd_pow_self _ (Finset.mem_filter.mp hi).2)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨∑ i, a i, ?_⟩
    rw [Ideal.mem_span_singleton, ← Finset.prod_pow, ← hprod]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ =>
      pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)))

end Together.Embedded
