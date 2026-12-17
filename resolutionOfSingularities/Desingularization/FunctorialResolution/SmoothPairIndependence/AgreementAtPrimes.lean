import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SmoothPairIndependence

open Desingularization.FunctorialResolution

section

variable {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]

theorem agreeNear_refl_of_ne_top {P : Ideal A} (hP : P ≠ ⊤) (S : Submodule A M) : SubmodulesAgreeAtPrime P S S := by
  unfold SubmodulesAgreeAtPrime
  refine ⟨1, fun h => hP ((Ideal.eq_top_iff_one P).2 h), fun x hx => ?_, fun x hx => ?_⟩ <;>
    simpa using hx

theorem agreeNear_refl {P : Ideal A} [hP : P.IsPrime] (S : Submodule A M) : SubmodulesAgreeAtPrime P S S := by
  exact agreeNear_refl_of_ne_top hP.ne_top S

theorem agreeNear_of_eq {P : Ideal A} [hP : P.IsPrime] {S₁ S₂ : Submodule A M} (h : S₁ = S₂) :
    SubmodulesAgreeAtPrime P S₁ S₂ := by
  subst h
  exact agreeNear_refl S₁

end

theorem exists_mul_mem_of_map_le {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A'] (M : Submonoid A)
    [IsLocalization M A'] {I I' : Ideal A} (h : I.map (algebraMap A A') ≤ I'.map (algebraMap A A')) {x : A}
    (hx : x ∈ I) : ∃ m ∈ M, m * x ∈ I' := by
  have hmem : algebraMap A A' x ∈ I'.map (algebraMap A A') := h (Ideal.mem_map_of_mem _ hx)
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff M A').1 hmem
  simp only at e
  rw [← map_mul] at e
  obtain ⟨⟨c, hc⟩, hc'⟩ := (IsLocalization.eq_iff_exists M A').1 e
  refine ⟨c * m, M.mul_mem hc hm, ?_⟩
  simp only at hc'
  have hcm : c * m * x = c * y := by rw [← hc']; ring
  rw [hcm]
  exact I'.mul_mem_left c hy

variable {B L : Type u} [CommRing B] [CommRing L] [Algebra B L]

theorem coe_mem_span_of_mem {R : Subalgebra B L} {S : Set L} {y : R}
    (hy : y ∈ Ideal.span {x : R | (x : L) ∈ S}) : (y : L) ∈ Submodule.span R S := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => simp
  | add x z _ _ hx hz => simpa using Submodule.add_mem _ hx hz
  | smul c x _ hx =>
    have h' := Submodule.smul_mem (Submodule.span R S) c hx
    simpa [Algebra.smul_def] using h'

theorem smul_coe_mem_span {R : Subalgebra B L} {S : Set L} {b : B} {a : L} (ha : a ∈ R)
    (hy : algebraMap B R b * ⟨a, ha⟩ ∈ Ideal.span {x : R | (x : L) ∈ S}) : b • a ∈ Submodule.span R S := by
  have h' := coe_mem_span_of_mem hy
  have he : ((algebraMap B R b * ⟨a, ha⟩ : R) : L) = b • a := by
    rw [Subalgebra.coe_mul, Algebra.smul_def]
    rfl
  rwa [he] at h'

theorem exists_common_smul {P : Ideal B} [hP : P.IsPrime] {R : Subalgebra B L} {S : Set L} (hS : S.Finite)
    (N : Submodule R L) (h : ∀ a ∈ S, ∃ b : B, b ∉ P ∧ b • a ∈ N) : ∃ s : B, s ∉ P ∧ ∀ a ∈ S, s • a ∈ N := by
  classical
  choose! f hf using h
  refine ⟨∏ a ∈ hS.toFinset, f a, ?_, ?_⟩
  · exact (P.primeCompl).prod_mem (fun a ha => (hf a (hS.mem_toFinset.1 ha)).1)
  · intro a ha
    have hat : a ∈ hS.toFinset := hS.mem_toFinset.2 ha
    rw [← Finset.mul_prod_erase _ f hat, mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem N _ (hf a ha).2

theorem smul_mem_of_span {R : Subalgebra B L} {S : Set L} (N : Submodule R L) (s : B)
    (h : ∀ a ∈ S, s • a ∈ N) : ∀ x ∈ Submodule.span R S, s • x ∈ N := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact N.add_mem hy hz
  | smul r y _ hy =>
    rw [← algebraMap_smul R s (r • y), smul_comm, algebraMap_smul]
    exact N.smul_mem r hy

theorem agreeNear_of_forall {P : Ideal B} [hP : P.IsPrime] {R : Subalgebra B L} {S₁ S₂ : Set L}
    (hS₁ : S₁.Finite) (hS₂ : S₂.Finite)
    (h₁₂ : ∀ a ∈ S₁, ∃ b : B, b ∉ P ∧ b • a ∈ Submodule.span R S₂)
    (h₂₁ : ∀ a ∈ S₂, ∃ b : B, b ∉ P ∧ b • a ∈ Submodule.span R S₁) :
    SubmodulesAgreeAtPrime P ((Submodule.span R S₁).restrictScalars B) ((Submodule.span R S₂).restrictScalars B) := by
  obtain ⟨s₁, hs₁, h₁⟩ := exists_common_smul hS₁ (Submodule.span R S₂) h₁₂
  obtain ⟨s₂, hs₂, h₂⟩ := exists_common_smul hS₂ (Submodule.span R S₁) h₂₁
  unfold SubmodulesAgreeAtPrime
  refine ⟨s₁ * s₂, fun hmul => (hP.mem_or_mem hmul).elim hs₁ hs₂, ?_, ?_⟩
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx ⊢
    rw [mul_comm, mul_smul]
    exact Submodule.smul_of_tower_mem _ s₂ (smul_mem_of_span _ s₁ h₁ x hx)
  · intro x hx
    rw [Submodule.restrictScalars_mem] at hx ⊢
    rw [mul_smul]
    exact Submodule.smul_of_tower_mem _ s₁ (smul_mem_of_span _ s₂ h₂ x hx)

theorem forall_smul_mem_of_primes {P : Ideal B} [P.IsPrime] {R : Subalgebra B L} {S₁ S₂ : Set L} (hS₁ : S₁ ⊆ R)
    (h : ∀ (𝔔 : Ideal R) [𝔔.IsPrime], 𝔔.comap (algebraMap B R) ≤ P →
      Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₁}) ≤
        Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₂})) :
    ∀ a ∈ S₁, ∃ b : B, b ∉ P ∧ b • a ∈ Submodule.span R S₂ := by
  intro a ha
  let J : Ideal R :=
    Submodule.comap (LinearMap.mulRight R (⟨a, hS₁ ha⟩ : R)) (Ideal.span {x : R | (x : L) ∈ S₂})
  by_contra hne
  push Not at hne
  have hdisj : Disjoint (J : Set R) ((P.primeCompl.map (algebraMap B R) : Submonoid R) : Set R) := by
    rw [Set.disjoint_left]
    intro z hJ hz
    obtain ⟨b, hb, rfl⟩ := Submonoid.mem_map.1 hz
    exact hne b hb (smul_coe_mem_span (hS₁ ha) hJ)
  obtain ⟨𝔔, h𝔔, hJ𝔔, hd⟩ := Ideal.exists_le_prime_disjoint J _ hdisj
  have hle : 𝔔.comap (algebraMap B R) ≤ P := by
    intro b hb
    by_contra hbP
    exact Set.disjoint_left.1 hd hb (Submonoid.mem_map.2 ⟨b, hbP, rfl⟩)
  have hmap := h 𝔔 hle
  have haI : (⟨a, hS₁ ha⟩ : R) ∈ Ideal.span {x : R | (x : L) ∈ S₁} := Ideal.subset_span ha
  obtain ⟨m, hm, hma⟩ := exists_mul_mem_of_map_le (A' := Localization.AtPrime 𝔔) 𝔔.primeCompl hmap haI
  exact hm (hJ𝔔 (show m * ⟨a, hS₁ ha⟩ ∈ Ideal.span {x : R | (x : L) ∈ S₂} from hma))

theorem agreeNear_of_primes {P : Ideal B} [P.IsPrime] {R : Subalgebra B L} {S₁ S₂ : Set L}
    (hS₁ : S₁.Finite) (hS₂ : S₂.Finite) (h₁ : S₁ ⊆ R) (h₂ : S₂ ⊆ R)
    (h : ∀ (𝔔 : Ideal R) [𝔔.IsPrime], 𝔔.comap (algebraMap B R) ≤ P →
      Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₁}) =
        Ideal.map (algebraMap R (Localization.AtPrime 𝔔)) (Ideal.span {x : R | (x : L) ∈ S₂})) :
    SubmodulesAgreeAtPrime P ((Submodule.span R S₁).restrictScalars B) ((Submodule.span R S₂).restrictScalars B) := by
  refine agreeNear_of_forall hS₁ hS₂ (forall_smul_mem_of_primes h₁ ?_) (forall_smul_mem_of_primes h₂ ?_)
  · intro 𝔔 _ h𝔔
    exact (h 𝔔 h𝔔).le
  · intro 𝔔 _ h𝔔
    exact (h 𝔔 h𝔔).ge

end Desingularization.FunctorialResolution.SmoothPairIndependence
