import Together.Embedded.Fitting.Syzygy
import Together.Embedded.Fitting.IdealAt

open AlgebraicGeometry CategoryTheory TopologicalSpace Matrix

universe u

namespace Together.Embedded

open Desingularization

structure FittingData (M : Scheme.{u}) (X : Closeds M) where
  ι : Type u
  [fintype : Fintype ι]
  U : ι → M.affineOpens
  cover : ∀ x : M, ∃ α, x ∈ (U α).1
  m : ι → ℕ
  g : ∀ α, Fin (m α) → Γ(M, (U α).1)
  span_g : ∀ α, (Scheme.IdealSheafData.vanishingIdeal X).ideal (U α) = Ideal.span (Set.range (g α))
  r : ι → ℕ
  Λ : ∀ α, Matrix (Fin (m α)) (Fin (r α)) Γ(M, (U α).1)
  span_Λ : ∀ α, Submodule.span Γ(M, (U α).1) (Set.range (Λ α)ᵀ) = syzygies (g α)

attribute [instance] FittingData.fintype

variable {M : Scheme.{u}} {X : Closeds M} {κ : Type*} [Fintype κ] [DecidableEq κ]

def otherCloseds (C : κ → Closeds M) (k : κ) : Closeds M :=
  (Finset.univ.filter (· ≠ k)).sup C

theorem mem_otherCloseds (C : κ → Closeds M) (k : κ) (x : M) :
    x ∈ (otherCloseds C k : Set M) ↔ ∃ k', k' ≠ k ∧ x ∈ (C k' : Set M) := by
  simp [otherCloseds, Closeds.coe_finset_sup]

noncomputable def fittingLocal (D : FittingData M X) (C : κ → Closeds M) (c : κ → ℕ) (α : D.ι) :
    Ideal Γ(M, (D.U α).1) :=
  (Scheme.IdealSheafData.vanishingIdeal X).ideal (D.U α) +
    ∑ k, minorsIdeal (D.Λ α) (D.m α - c k) *
      (Scheme.IdealSheafData.vanishingIdeal (otherCloseds C k)).ideal (D.U α)

noncomputable def fittingFactor (D : FittingData M X) (C : κ → Closeds M) (c : κ → ℕ) (α : D.ι) :
    M.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop
    ((fittingLocal D C c α).map (Scheme.ΓSpecIso Γ(M, (D.U α).1)).inv.hom)).map
      (D.U α).2.fromSpec

noncomputable def fittingIdeal (D : FittingData M X) (C : κ → Closeds M) (c : κ → ℕ) :
    M.IdealSheafData :=
  ∏ α, fittingFactor D C c α

theorem zeroLocus_map_ΓSpecIso_inv {R : CommRingCat.{u}} (J : Ideal R) :
    (Spec R).zeroLocus (U := ⊤) ((J.map (Scheme.ΓSpecIso R).inv.hom : Ideal Γ(Spec R, ⊤)) :
      Set Γ(Spec R, ⊤)) = {y | J ≤ y.asIdeal} := by
  rw [Ideal.map, Scheme.zeroLocus_span]
  ext y
  rw [Scheme.mem_zeroLocus_iff]
  constructor
  · intro hy a ha
    have := hy _ ⟨a, ha, rfl⟩
    rw [basicOpen_eq_of_affine] at this
    by_contra hna
    exact this ((PrimeSpectrum.mem_basicOpen _ _).mpr hna)
  · rintro hy _ ⟨a, ha, rfl⟩
    rw [basicOpen_eq_of_affine]
    intro hb
    exact ((PrimeSpectrum.mem_basicOpen _ _).mp hb) (hy ha)

theorem ideal_fittingFactor [QuasiSeparatedSpace M] (D : FittingData M X) (C : κ → Closeds M)
    (c : κ → ℕ) (α : D.ι) :
    (fittingFactor D C c α).ideal (D.U α) = fittingLocal D C c α := by
  have H : IsAffineOpen ((D.U α).2.fromSpec ⁻¹ᵁ (D.U α).1) := by
    rw [(D.U α).2.fromSpec_preimage_self]; exact isAffineOpen_top _
  rw [fittingFactor, Scheme.IdealSheafData.ideal_map _ _ _ H,
    Scheme.IdealSheafData.ofIdealTop_ideal, (D.U α).2.fromSpec_app_self, CommRingCat.hom_comp,
    ← Ideal.comap_comap]
  have hr : (Spec Γ(M, (D.U α).1)).presheaf.map
      (homOfLE le_top : (D.U α).2.fromSpec ⁻¹ᵁ (D.U α).1 ⟶ ⊤).op =
      (Spec Γ(M, (D.U α).1)).presheaf.map (eqToHom (D.U α).2.fromSpec_preimage_self).op := by
    congr 1
  rw [hr, Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _),
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso _)]

theorem coe_support_fittingFactor [QuasiSeparatedSpace M] (D : FittingData M X)
    (C : κ → Closeds M) (c : κ → ℕ) (α : D.ι) :
    ((fittingFactor D C c α).support : Set M) =
      closure ((D.U α).2.fromSpec '' {y | fittingLocal D C c α ≤ y.asIdeal}) := by
  rw [fittingFactor, Scheme.IdealSheafData.support_map, Closeds.coe_closure,
    Scheme.IdealSheafData.coe_support_ofIdealTop, zeroLocus_map_ΓSpecIso_inv]

theorem support_fittingFactor_subset [QuasiSeparatedSpace M] (D : FittingData M X)
    (C : κ → Closeds M) (c : κ → ℕ) (Z : Closeds M)
    (h : ∀ x ∈ (X : Set M), x ∉ (Z : Set M) → ∃ k, x ∈ (C k : Set M) ∧
      (∀ k', k' ≠ k → x ∉ (C k' : Set M)) ∧ ∃ f : Fin (c k) → M.presheaf.stalk x,
        idealAt (Scheme.IdealSheafData.vanishingIdeal X) x = Ideal.span (Set.range f))
    (α : D.ι) : ((fittingFactor D C c α).support : Set M) ⊆ Z := by
  rw [coe_support_fittingFactor]
  refine closure_minimal ?_ Z.2
  have hU : IsAffineOpen (D.U α).1 := (D.U α).2
  rintro _ ⟨y, hy, rfl⟩
  change hU.fromSpec y ∈ (Z : Set M)
  generalize hx : hU.fromSpec y = x
  have hxU : x ∈ (D.U α).1 := by
    have := hU.range_fromSpec.subset ⟨y, rfl⟩
    rw [← hx]; exact this
  have hy' : hU.primeIdealOf ⟨x, hxU⟩ = y :=
    hU.fromSpec.isOpenEmbedding.injective (by rw [hU.fromSpec_primeIdealOf, hx])
  have hΦ : fittingLocal D C c α ≤ y.asIdeal := hy
  have mem_of_le : ∀ S : Closeds M,
      (Scheme.IdealSheafData.vanishingIdeal S).ideal (D.U α) ≤ y.asIdeal → x ∈ (S : Set M) := by
    intro S hS
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal] at hS
    have hcl : IsClosed (X := PrimeSpectrum Γ(M, (D.U α).1)) (hU.fromSpec ⁻¹' (S : Set M)) :=
      S.2.preimage hU.fromSpec.continuous
    obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hcl
    have hJle : J ≤ y.asIdeal := by
      refine le_trans ?_ hS
      rw [hJ, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
      exact Ideal.le_radical
    have h3 : (y : PrimeSpectrum Γ(M, (D.U α).1)) ∈ PrimeSpectrum.zeroLocus (J : Set _) :=
      (PrimeSpectrum.mem_zeroLocus _ _).mpr hJle
    rw [← hJ] at h3
    rw [← hx]
    exact h3
  have hxX : x ∈ (X : Set M) := mem_of_le X (le_trans le_sup_left hΦ)
  by_contra hxZ
  obtain ⟨k, -, hother, f, hf⟩ := h x hxX hxZ
  have hK : ¬ (Scheme.IdealSheafData.vanishingIdeal (otherCloseds C k)).ideal (D.U α) ≤
      y.asIdeal := by
    intro hle
    obtain ⟨k', hk', hx'⟩ := (mem_otherCloseds C k x).mp (mem_of_le _ hle)
    exact hother k' hk' hx'
  have hF : ¬ minorsIdeal (D.Λ α) (D.m α - c k) ≤ y.asIdeal := by
    letI := TopCat.Presheaf.algebra_section_stalk M.presheaf ⟨x, hxU⟩
    haveI := hU.isLocalization_stalk ⟨x, hxU⟩
    rw [← hy']
    refine minorsIdeal_not_le_of_isLocalization (B := M.presheaf.stalk x) _ (D.g α) (D.Λ α)
      (D.span_Λ α) f ?_
    rw [← hf, idealAt_eq_map_germ _ (D.U α) x hxU, D.span_g α, Ideal.map_span, ← Set.range_comp]
    rfl
  have hprod : minorsIdeal (D.Λ α) (D.m α - c k) *
      (Scheme.IdealSheafData.vanishingIdeal (otherCloseds C k)).ideal (D.U α) ≤ y.asIdeal := by
    refine le_trans ?_ hΦ
    refine le_trans ?_ le_sup_right
    exact Finset.single_le_sum (f := fun k => minorsIdeal (D.Λ α) (D.m α - c k) *
      (Scheme.IdealSheafData.vanishingIdeal (otherCloseds C k)).ideal (D.U α))
      (fun _ _ => bot_le) (Finset.mem_univ k)
  rcases (Ideal.IsPrime.mul_le y.isPrime).mp hprod with h1 | h2
  · exact hF h1
  · exact hK h2

theorem support_fittingIdeal_subset [QuasiSeparatedSpace M] (D : FittingData M X)
    (C : κ → Closeds M) (c : κ → ℕ) (Z : Closeds M)
    (h : ∀ x ∈ (X : Set M), x ∉ (Z : Set M) → ∃ k, x ∈ (C k : Set M) ∧
      (∀ k', k' ≠ k → x ∉ (C k' : Set M)) ∧ ∃ f : Fin (c k) → M.presheaf.stalk x,
        idealAt (Scheme.IdealSheafData.vanishingIdeal X) x = Ideal.span (Set.range f)) :
    ((fittingIdeal D C c).support : Set M) ⊆ Z := by
  unfold fittingIdeal
  refine Finset.prod_induction _ (fun J : M.IdealSheafData => (J.support : Set M) ⊆ Z) ?_ ?_ ?_
  · intro a b ha hb
    rw [Scheme.IdealSheafData.support_mul]
    exact Set.union_subset ha hb
  · show ((⊤ : M.IdealSheafData).support : Set M) ⊆ Z
    rw [Scheme.IdealSheafData.support_top]
    exact Set.empty_subset _
  · intro α _
    exact support_fittingFactor_subset D C c Z h α

theorem FittingData.nonempty [IsNoetherian M] (X : Closeds M) : Nonempty (FittingData M X) := by
  classical
  have hcov : (Set.univ : Set M) ⊆ ⋃ U : M.affineOpens, (U.1 : Set M) := by
    intro x _
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      M.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : M.affineOpens => (U.1 : Set M))
    (fun U => U.1.2) hcov
  have hgen : ∀ U : M.affineOpens, ∃ (m : ℕ) (g : Fin m → Γ(M, U.1)),
      (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (Set.range g) := by
    intro U
    haveI := IsLocallyNoetherian.component_noetherian U
    obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian ((Scheme.IdealSheafData.vanishingIdeal X).ideal U))
    exact ⟨m, g, hg.symm⟩
  choose m g hg using hgen
  have hsyz : ∀ U : M.affineOpens, ∃ (r : ℕ) (Λ : Matrix (Fin (m U)) (Fin r) Γ(M, U.1)),
      Submodule.span Γ(M, U.1) (Set.range Λᵀ) = syzygies (g U) := by
    intro U
    haveI := IsLocallyNoetherian.component_noetherian U
    obtain ⟨r, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (IsNoetherian.noetherian (syzygies (g U)))
    exact ⟨r, Matrix.of fun i j => s j i, by rw [← hs]; rfl⟩
  choose r Λ hΛ using hsyz
  refine ⟨@FittingData.mk M X {U // U ∈ t} inferInstance (fun α => α.1) ?_ (fun α => m α.1)
    (fun α => g α.1) (fun α => hg α.1) (fun α => r α.1) (fun α => Λ α.1) (fun α => hΛ α.1)⟩
  intro x
  obtain ⟨U, hUt, hxU⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨⟨U, hUt⟩, hxU⟩

end Together.Embedded
