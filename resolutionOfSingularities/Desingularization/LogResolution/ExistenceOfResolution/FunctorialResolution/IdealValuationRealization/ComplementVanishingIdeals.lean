import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.IdealNorms
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ComplementVanishingIdeals
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

section

variable {X : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal (U : X.Opens) : X.IdealSheafData :=
  vanishingIdeal ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.basicOpen_le_of_mem_complementVanishingIdeal (U V : X.affineOpens) {n : Γ(X, V)} (hn : n ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).ideal V) :
    X.basicOpen n ≤ U.1 := by
  intro x hx
  have hxV : x ∈ V.1 := X.basicOpen_le n hx
  obtain ⟨q, rfl⟩ : x ∈ Set.range V.2.fromSpec.base := by rw [V.2.range_fromSpec]; exact hxV
  by_contra hxU
  have h1 : n ∈ q.asIdeal := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal, vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal] at hn
    exact hn q hxU
  have h2 : q ∈ (V.2.fromSpec ⁻¹ᵁ X.basicOpen n : Set _) := hx
  rw [V.2.fromSpec_preimage_basicOpen] at h2
  exact h2 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_pow_mul_mem_of_le_on_affine (U V : X.affineOpens) {A B : X.IdealSheafData} (h : A.ideal U ≤ B.ideal U)
    {n : Γ(X, V)} (hn : n ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).ideal V) {a : Γ(X, V)} (ha : a ∈ A.ideal V) :
    ∃ e : ℕ, n ^ e * a ∈ B.ideal V := by
  have hDU : X.affineBasicOpen n ≤ U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.basicOpen_le_of_mem_complementVanishingIdeal U V hn
  have hDV : X.affineBasicOpen n ≤ V := X.basicOpen_le n
  have hDV' : X.basicOpen n ≤ V.1 := X.basicOpen_le n
  let F := X.presheaf.map (homOfLE hDV').op
  have h1 : F.hom a ∈ A.ideal (X.affineBasicOpen n) := by
    rw [← A.map_ideal hDV]; exact Ideal.mem_map_of_mem _ ha
  have h2 : A.ideal (X.affineBasicOpen n) ≤ B.ideal (X.affineBasicOpen n) := by
    rw [← A.map_ideal hDU, ← B.map_ideal hDU]; exact Ideal.map_mono h
  have h3 : F.hom a ∈ (B.ideal V).map F.hom := by
    have e : (B.ideal V).map F.hom = B.ideal (X.affineBasicOpen n) := B.map_ideal hDV
    rw [e]; exact h2 h1
  let _ : Algebra Γ(X, V) Γ(X, X.affineBasicOpen n) := F.hom.toAlgebra
  have : IsLocalization.Away n Γ(X, X.basicOpen n) := V.2.isLocalization_of_eq_basicOpen _ _ rfl
  obtain ⟨⟨⟨b, hb⟩, ⟨m, hm⟩⟩, heq⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers n) Γ(X, X.basicOpen n)).1 h3
  change F.hom a * F.hom m = F.hom b at heq
  rw [← map_mul] at heq
  obtain ⟨⟨c, hc⟩, hceq⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers n) Γ(X, X.basicOpen n)).1 heq
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨j, rfl⟩ := hc
  refine ⟨j + i, ?_⟩
  simp only at hceq
  rw [pow_add, mul_assoc, mul_comm (n ^ i) a, hceq]
  exact Ideal.mul_mem_left _ _ hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_pow_mul_le_of_le_on_affine (U V : X.affineOpens) [IsNoetherianRing Γ(X, V)] {A B : X.IdealSheafData}
    (h : A.ideal U ≤ B.ideal U) : ∃ k : ℕ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).ideal V ^ k * A.ideal V ≤ B.ideal V := by
  let C : Ideal Γ(X, V) := (B.ideal V).colon (A.ideal V : Set Γ(X, V))
  have hrad : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).ideal V ≤ C.radical := by
    intro n hn
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (A.ideal V)
    have hex : ∀ a ∈ s, ∃ e : ℕ, n ^ e * a ∈ B.ideal V := fun a ha =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_pow_mul_mem_of_le_on_affine U V h hn (hs ▸ Submodule.subset_span ha)
    choose! e he using hex
    refine ⟨s.sup e, ?_⟩
    rw [Submodule.mem_colon]
    have hle : A.ideal V ≤ (B.ideal V).colon {n ^ s.sup e} := by
      rw [← hs, Ideal.span_le]
      intro a ha
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm,
        ← Nat.sub_add_cancel (Finset.le_sup (f := e) ha), pow_add, mul_assoc]
      exact Ideal.mul_mem_left _ _ (he a ha)
    intro x hx
    have := hle hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at this
    exact this
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨k, Ideal.mul_le.2 fun r hr a ha => ?_⟩
  have := hk hr
  rw [Submodule.mem_colon] at this
  exact this a ha

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ComplementVanishingIdeals
