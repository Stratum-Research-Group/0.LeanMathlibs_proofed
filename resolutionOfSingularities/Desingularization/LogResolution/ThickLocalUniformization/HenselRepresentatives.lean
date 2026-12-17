import Desingularization.LogResolution.ThickLocalUniformization.MaximalIdealPowerApproximation
import Desingularization.LogResolution.ThickLocalUniformization.CommonPresentation
import Desingularization.LogResolution.ThickLocalUniformization.RepresentingSubringDefs
open IsLocalRing MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
open Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {κ R F : Type u} [Field κ] [CommRing R] [Algebra κ R] [IsNoetherianRing R] [IsLocalRing R]
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

instance instIsAdicCompleteMapAdicCompletion : IsAdicComplete
    (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
    (AdicCompletion (maximalIdeal R) R) :=
  AdicCompletion.isAdicComplete_self _ (IsNoetherian.noetherian _)

variable (κ F) in
def IsHenselRepresentative (c : AdicCompletion (maximalIdeal R) R) : Prop :=
  ∃ (g : (R →+* F) → F) (a : R), IsPresentedFunctionWithResidue κ (maximalIdeal R) g a ∧ Represents (maximalIdeal R) g c ∧
    c - algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)

theorem map_algebraMap_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') (a : R) :
    π' (algebraMap R (AdicCompletion (maximalIdeal R) R) a) = π a :=
  RingHom.congr_fun h.1 a

theorem isHenselRepresentative_algebraMap (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) (a : R) :
    IsHenselRepresentative κ F (algebraMap R (AdicCompletion (maximalIdeal R) R) a) :=
  ⟨fun π => π a, a, hR.1 a, fun _ _ _ h => (map_algebraMap_of_isCompletionExtension h a).symm, by simp⟩

theorem isHenselRepresentative_add (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) {c d : AdicCompletion (maximalIdeal R) R}
    (hc : IsHenselRepresentative κ F c) (hd : IsHenselRepresentative κ F d) : IsHenselRepresentative κ F (c + d) := by
  obtain ⟨f, a, h1, h2, h3⟩ := hc
  obtain ⟨g, b, k1, k2, k3⟩ := hd
  refine ⟨_, _, (hR.2.1 f g a b h1 k1).1, fun π hπ π' h => by
    beta_reduce; rw [map_add, h2 π hπ π' h, k2 π hπ π' h], ?_⟩
  have e : c + d - algebraMap R (AdicCompletion (maximalIdeal R) R) (a + b) =
      (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) +
        (d - algebraMap R (AdicCompletion (maximalIdeal R) R) b) := by
    rw [map_add]; ring
  rw [e]; exact add_mem h3 k3

theorem isHenselRepresentative_mul (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) {c d : AdicCompletion (maximalIdeal R) R}
    (hc : IsHenselRepresentative κ F c) (hd : IsHenselRepresentative κ F d) : IsHenselRepresentative κ F (c * d) := by
  obtain ⟨f, a, h1, h2, h3⟩ := hc
  obtain ⟨g, b, k1, k2, k3⟩ := hd
  refine ⟨_, _, (hR.2.1 f g a b h1 k1).2.1, fun π hπ π' h => by
    beta_reduce; rw [map_mul, h2 π hπ π' h, k2 π hπ π' h], ?_⟩
  have e : c * d - algebraMap R (AdicCompletion (maximalIdeal R) R) (a * b) =
      (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) * d +
        algebraMap R (AdicCompletion (maximalIdeal R) R) a *
          (d - algebraMap R (AdicCompletion (maximalIdeal R) R) b) := by
    rw [map_mul]; ring
  rw [e]; exact add_mem (Ideal.mul_mem_right _ _ h3) (Ideal.mul_mem_left _ _ k3)

theorem isUnit_of_sub_algebraMap_mem {c : AdicCompletion (maximalIdeal R) R} {a : R} (hc : IsUnit c)
    (h : c - algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) : IsUnit a := by
  by_contra ha
  have h1 : algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) :=
    Ideal.mem_map_of_mem _ ha
  have e : c = (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) +
      algebraMap R (AdicCompletion (maximalIdeal R) R) a := by ring
  exact not_isUnit_of_mem (e ▸ add_mem h h1) hc

theorem isHenselRepresentative_of_mul_eq_one (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) {c d : AdicCompletion (maximalIdeal R) R}
    (hcd : c * d = 1) (hc : IsHenselRepresentative κ F c) : IsHenselRepresentative κ F d := by
  obtain ⟨f, a, h1, h2, h3⟩ := hc
  obtain ⟨u, hu⟩ := (isUnit_of_sub_algebraMap_mem (IsUnit.of_mul_eq_one d hcd) h3).exists_left_inv
  refine ⟨_, u, hR.2.2.2.2.2 f a u h1 (by simp [hu]), fun π hπ π' h => ?_, ?_⟩
  · beta_reduce
    rw [h2 π hπ π' h]
    exact (eq_inv_of_mul_eq_one_right (by rw [← map_mul, hcd, map_one])).symm
  · have hu' : algebraMap R (AdicCompletion (maximalIdeal R) R) u *
        algebraMap R (AdicCompletion (maximalIdeal R) R) a = 1 := by
      rw [← map_mul, hu, map_one]
    have e : d - algebraMap R (AdicCompletion (maximalIdeal R) R) u =
        -(d * algebraMap R (AdicCompletion (maximalIdeal R) R) u) *
          (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) := by
      linear_combination (-d) * hu' + algebraMap R (AdicCompletion (maximalIdeal R) R) u * hcd
    rw [e]; exact Ideal.mul_mem_left _ _ h3

theorem map_seriesLimit_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') {N : ℕ} (ψ : MvPowerSeries (Fin N) κ)
    (x : Fin N → AdicCompletion (maximalIdeal R) R)
    (hx : ∀ i, x i ∈ Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) :
    π' (seriesLimit (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
      (fun d => algebraMap R (AdicCompletion (maximalIdeal R) R) (algebraMap κ R (ψ d))) x) =
      ∑' d : Fin N →₀ ℕ, π (algebraMap κ R (ψ d)) * ∏ i, π' (x i) ^ d i := by
  obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow
    (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
    (Ideal.FG.map (IsNoetherian.noetherian _) _) π' h.2
  rw [map_seriesLimit_eq_tsum (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
    _ x hx π' θ h0 h1 hb]
  simp only [map_algebraMap_of_isCompletionExtension h]

variable (P : ImplicitPresentation κ (maximalIdeal R)) (y : Fin P.m → AdicCompletion (maximalIdeal R) R)
  (hy : ∀ a, y a - algebraMap R _ (P.y₀ a) ∈
    Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
include hy

theorem mem_of_initialValue_mem {a : Fin P.m} (ha : P.y₀ a ∈ maximalIdeal R) :
    y a ∈ Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) := by
  have e : y a = (y a - algebraMap R (AdicCompletion (maximalIdeal R) R) (P.y₀ a)) +
      algebraMap R (AdicCompletion (maximalIdeal R) R) (P.y₀ a) := by ring
  rw [e]; exact add_mem (hy a) (Ideal.mem_map_of_mem _ ha)

theorem map_eval₂_extendedValues_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') (z : MvPolynomial (Fin P.m ⊕ Fin P.r) R) :
    π' (eval₂ (algebraMap R (AdicCompletion (maximalIdeal R) R))
      (extendedValues (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) P y) z) =
      eval₂ π (Sum.elim (fun a => π' (y a)) (P.seriesValue π fun a => π' (y a))) z := by
  rw [eval₂_comp_left, h.1]
  congr 1
  funext v
  rcases v with a | l
  · rfl
  · exact map_seriesLimit_of_isCompletionExtension h (P.φ l) (fun i => y (P.arg l i)) fun i => mem_of_initialValue_mem P y hy (P.harg l i)

variable (hG : ∀ j, eval₂ (algebraMap R _) (extendedValues (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R))
  (maximalIdeal R)) (algebraMap R _) P y) (P.G j) = 0)
include hG

theorem isSolutionAt_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') : P.IsSolutionAt π fun a => π' (y a) := by
  refine ⟨fun j => ?_, fun a => ?_⟩
  · rw [← map_eval₂_extendedValues_of_isCompletionExtension P y hy h, hG j, map_zero]
  · rw [← map_algebraMap_of_isCompletionExtension h, ← map_sub]; exact h.2.2 _ (hy a)

theorem represents_eval₂_of_isGivenByPolynomial {z : MvPolynomial (Fin P.m ⊕ Fin P.r) R} {f : (R →+* F) → F} {a : R}
    (hz : IsGivenByPolynomial P z f a) :
    Represents (maximalIdeal R) f (eval₂ (algebraMap R (AdicCompletion (maximalIdeal R) R))
      (extendedValues (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) P y) z) := fun π hπ π' h => by
  rw [map_eval₂_extendedValues_of_isCompletionExtension P y hy h]; exact hz.2 π hπ _ (isSolutionAt_of_isCompletionExtension P y hy hG h)

open Classical in
omit hy hG in
noncomputable def representedFunction (c : AdicCompletion (maximalIdeal R) R) (π : R →+* F) : F :=
  if hπ : IsAdmissible (maximalIdeal R) π then
    ExtensionToCompletion.extendToCompletion (maximalIdeal R) π hπ (IsNoetherian.noetherian _) c else 0

omit hy hG in
theorem represents_representedFunction (c : AdicCompletion (maximalIdeal R) R) : Represents (maximalIdeal R) (representedFunction (F := F) c) c :=
  fun π hπ π' h => by
    rw [representedFunction, dif_pos hπ, ExtensionToCompletion.eq_extendToCompletion_of_isCompletionExtension (maximalIdeal R) π hπ (IsNoetherian.noetherian _) π' h]

theorem exists_isCompletionExtension_of_isSolutionAt (hS : ExistsUniqueSolution κ (maximalIdeal R) (F := F)) {π : R →+* F} (hπ : IsAdmissible (maximalIdeal R) π)
    {Y : Fin P.m → F} (hY : P.IsSolutionAt π Y) :
    ∃ π', IsCompletionExtension (maximalIdeal R) π π' ∧ Y = fun a => π' (y a) := by
  have h := ExtensionToCompletion.isCompletionExtension_extendToCompletion (maximalIdeal R) π hπ (IsNoetherian.noetherian _)
  exact ⟨_, h, (hS P π hπ).unique hY (isSolutionAt_of_isCompletionExtension P y hy hG h)⟩

theorem isHenselRepresentative_solution (hS : ExistsUniqueSolution κ (maximalIdeal R) (F := F)) (a : Fin P.m) : IsHenselRepresentative κ F (y a) := by
  refine ⟨representedFunction (y a), P.y₀ a, ⟨P, X (Sum.inl a), by simp, fun π hπ Y hY => ?_⟩, represents_representedFunction _, hy a⟩
  obtain ⟨π', h, rfl⟩ := exists_isCompletionExtension_of_isSolutionAt P y hy hG hS hπ hY
  rw [represents_representedFunction (y a) π hπ π' h, eval₂_X]; rfl

theorem isHenselRepresentative_seriesLimit (hS : ExistsUniqueSolution κ (maximalIdeal R) (F := F)) {N : ℕ} (e : Fin N → Fin P.m)
    (he : ∀ i, P.y₀ (e i) ∈ maximalIdeal R) (ψ : MvPowerSeries (Fin N) κ) :
    IsHenselRepresentative κ F (seriesLimit (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
      (fun d => algebraMap R (AdicCompletion (maximalIdeal R) R) (algebraMap κ R (ψ d)))
      fun i => y (e i)) := by
  have hx : ∀ i, y (e i) ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) :=
    fun i => mem_of_initialValue_mem P y hy (he i)
  refine ⟨representedFunction _, algebraMap κ R (ψ 0), isPresentedFunctionWithResidue_of_tsum P e he ψ _ fun π hπ Y hY => ?_, represents_representedFunction _,
    seriesLimit_sub_const_mem (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
      _ _ hx⟩
  obtain ⟨π', h, rfl⟩ := exists_isCompletionExtension_of_isSolutionAt P y hy hG hS hπ hY
  rw [represents_representedFunction _ π hπ π' h, map_seriesLimit_of_isCompletionExtension h ψ _ hx]

end Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
