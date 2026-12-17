import Mathlib

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum

section Lift
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

noncomputable def descendAddHomAlongSurjective (π : A →+ B) (hπ : Function.Surjective π) (g : A →+ C)
    (h : ∀ a, π a = 0 → g a = 0) : B →+ C :=
  AddMonoidHom.liftOfRightInverse π (Function.surjInv hπ) (Function.rightInverse_surjInv hπ)
    ⟨g, fun a ha => h a ha⟩

theorem descendAddHomAlongSurjective_apply (π : A →+ B) (hπ : Function.Surjective π) (g : A →+ C)
    (h : ∀ a, π a = 0 → g a = 0) (a : A) : descendAddHomAlongSurjective π hπ g h (π a) = g a :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ a

end Lift

section Der

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [IsLocalRing R]

theorem derivation_map_mem_maximalIdeal_sq (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {x : R} (hx : x ∈ maximalIdeal R ^ 2) : δ x ∈ maximalIdeal R ^ 2 := by
  rw [pow_two] at hx ⊢
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Ideal.add_mem _ (Ideal.mul_mem_mul ha (hδ b hb)) ?_
    rw [_root_.mul_comm b (δ a)]
    exact Ideal.mul_mem_mul (hδ a ha) hb
  · intro x y hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy

noncomputable def residueDerivationAddHom (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) :
    ResidueField R →+ ResidueField R :=
  descendAddHomAlongSurjective (residue R).toAddMonoidHom residue_surjective
    ((residue R).toAddMonoidHom.comp (δ : R →ₗ[k] R).toAddMonoidHom)
    (fun a ha => by
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, AddMonoidHom.coe_comp,
        Function.comp_apply, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe] at ha ⊢
      exact (residue_eq_zero_iff _).mpr (hδ a ((residue_eq_zero_iff a).mp ha)))

theorem residueDerivationAddHom_residue (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (x : R) : residueDerivationAddHom δ hδ (residue R x) = residue R (δ x) :=
  descendAddHomAlongSurjective_apply _ _ _ _ x

noncomputable def residueDerivation (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) :
    Derivation ℤ (ResidueField R) (ResidueField R) where
  toFun := residueDerivationAddHom δ hδ
  map_add' := map_add _
  map_smul' z x := by
    simp only [RingHom.id_apply]
    exact map_zsmul (residueDerivationAddHom δ hδ) z x
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_one (residue R), residueDerivationAddHom_residue, Derivation.map_one_eq_zero, map_zero]
  leibniz' a b := by
    obtain ⟨x, rfl⟩ := residue_surjective a
    obtain ⟨y, rfl⟩ := residue_surjective b
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← map_mul, residueDerivationAddHom_residue, residueDerivationAddHom_residue, residueDerivationAddHom_residue, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem residueDerivation_residue (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (x : R) : residueDerivation δ hδ (residue R x) = residue R (δ x) :=
  residueDerivationAddHom_residue δ hδ x

def derivationRestrictMaximalIdeal (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) :
    maximalIdeal R →+ maximalIdeal R where
  toFun x := ⟨δ x, hδ x x.2⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

noncomputable def cotangentDerivationMap (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R) :
    CotangentSpace R →+ CotangentSpace R :=
  descendAddHomAlongSurjective (maximalIdeal R).toCotangent.toAddMonoidHom (Ideal.toCotangent_surjective _)
    ((maximalIdeal R).toCotangent.toAddMonoidHom.comp (derivationRestrictMaximalIdeal δ hδ))
    (fun a ha => by
      simp only [LinearMap.toAddMonoidHom_coe, AddMonoidHom.coe_comp, Function.comp_apply] at ha ⊢
      rw [Ideal.toCotangent_eq_zero] at ha ⊢
      exact derivation_map_mem_maximalIdeal_sq δ hδ ha)

theorem cotangentDerivationMap_toCotangent (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (x : maximalIdeal R) :
    cotangentDerivationMap δ hδ ((maximalIdeal R).toCotangent x) = (maximalIdeal R).toCotangent (derivationRestrictMaximalIdeal δ hδ x) :=
  descendAddHomAlongSurjective_apply _ _ _ _ x

theorem residue_smul_toCotangent (h : R) (x : maximalIdeal R) :
    residue R h • (maximalIdeal R).toCotangent x = (maximalIdeal R).toCotangent (h • x) := by
  rw [map_smul]; rfl

theorem cotangentDerivationMap_smul (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    (c : ResidueField R) (z : CotangentSpace R) :
    cotangentDerivationMap δ hδ (c • z) = residueDerivation δ hδ c • z + c • cotangentDerivationMap δ hδ z := by
  obtain ⟨h, rfl⟩ := residue_surjective c
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  rw [residue_smul_toCotangent, cotangentDerivationMap_toCotangent, cotangentDerivationMap_toCotangent, residueDerivation_residue,
    residue_smul_toCotangent, residue_smul_toCotangent, ← map_add]
  congr 1
  ext
  simp [derivationRestrictMaximalIdeal, Derivation.leibniz, smul_eq_mul]
  ring

end Der

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum

section Nsp

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [IsLocalRing R]

noncomputable def cotangentSpanOfFamily {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) :
    Submodule (ResidueField R) (CotangentSpace R) :=
  Submodule.span (ResidueField R) (Set.range fun i => (maximalIdeal R).toCotangent ⟨u i, hu i⟩)

abbrev CotangentQuotient {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) : Type _ :=
  CotangentSpace R ⧸ cotangentSpanOfFamily u hu

noncomputable def toCotangentQuotient {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) :
    maximalIdeal R →+ CotangentQuotient u hu :=
  (cotangentSpanOfFamily u hu).mkQ.toAddMonoidHom.comp (maximalIdeal R).toCotangent.toAddMonoidHom

theorem toCotangentQuotient_apply {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (x : maximalIdeal R) :
    toCotangentQuotient u hu x = Submodule.Quotient.mk ((maximalIdeal R).toCotangent x) := rfl

theorem toCotangentQuotient_surjective {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) :
    Function.Surjective (toCotangentQuotient u hu) := by
  intro w
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  exact ⟨x, rfl⟩

theorem toCotangentQuotient_smul {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (h : R)
    (x : maximalIdeal R) : toCotangentQuotient u hu (h • x) = residue R h • toCotangentQuotient u hu x := by
  rw [toCotangentQuotient_apply, toCotangentQuotient_apply, ← residue_smul_toCotangent, Submodule.Quotient.mk_smul]

theorem toCotangent_sum_smul {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (h : Fin s → R) :
    (maximalIdeal R).toCotangent (∑ i, h i • (⟨u i, hu i⟩ : maximalIdeal R)) =
      ∑ i, residue R (h i) • (maximalIdeal R).toCotangent ⟨u i, hu i⟩ := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (residue_smul_toCotangent _ _).symm

theorem toCotangentQuotient_eq_zero_iff {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R)
    (x : maximalIdeal R) :
    toCotangentQuotient u hu x = 0 ↔ (x : R) ∈ maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range u) := by
  rw [toCotangentQuotient_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    let h : Fin s → R := fun i => Function.surjInv residue_surjective (c i)
    have hh : ∀ i, residue R (h i) = c i := fun i => Function.surjInv_eq residue_surjective (c i)
    have e : (maximalIdeal R).toCotangent (x - ∑ i, h i • (⟨u i, hu i⟩ : maximalIdeal R)) = 0 := by
      rw [map_sub, toCotangent_sum_smul]
      simp only [hh]
      rw [hc, sub_self]
    rw [Ideal.toCotangent_eq_zero] at e
    have e2 : (x : R) = ((x - ∑ i, h i • (⟨u i, hu i⟩ : maximalIdeal R) : maximalIdeal R) : R) +
        ∑ i, h i * u i := by
      simp
    rw [e2]
    refine Submodule.add_mem_sup e ?_
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · intro hx
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
    have hz' : z ∈ Submodule.span R (Set.range u) := hz
    obtain ⟨h, hh⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hz'
    have hym : y ∈ maximalIdeal R := by
      have : maximalIdeal R ^ 2 ≤ maximalIdeal R := Ideal.pow_le_self two_ne_zero
      exact this hy
    have e : x = ⟨y, hym⟩ + ∑ i, h i • (⟨u i, hu i⟩ : maximalIdeal R) := by
      ext
      simp [← hyz, ← hh]
    rw [e, map_add, toCotangent_sum_smul]
    have h0 : (maximalIdeal R).toCotangent ⟨y, hym⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).mpr hy
    rw [h0, zero_add]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem cotangentDerivationMap_mem_cotangentSpanOfFamily (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    {z : CotangentSpace R} (hz : z ∈ cotangentSpanOfFamily u hu) : cotangentDerivationMap δ hδ z ∈ cotangentSpanOfFamily u hu := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    obtain ⟨a, ha⟩ := hlog i
    rw [cotangentDerivationMap_toCotangent]
    have : derivationRestrictMaximalIdeal δ hδ ⟨u i, hu i⟩ = a • (⟨u i, hu i⟩ : maximalIdeal R) := by
      ext; simp [derivationRestrictMaximalIdeal, ha]
    rw [this, ← residue_smul_toCotangent]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x hx' hx =>
    rw [cotangentDerivationMap_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ _ hx)

noncomputable def cotangentQuotientConnection (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i) :
    CotangentQuotient u hu →+ CotangentQuotient u hu :=
  descendAddHomAlongSurjective (cotangentSpanOfFamily u hu).mkQ.toAddMonoidHom (Submodule.mkQ_surjective _)
    ((cotangentSpanOfFamily u hu).mkQ.toAddMonoidHom.comp (cotangentDerivationMap δ hδ))
    (fun a ha => by
      simp only [LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, AddMonoidHom.coe_comp,
        Function.comp_apply, Submodule.Quotient.mk_eq_zero] at ha ⊢
      exact cotangentDerivationMap_mem_cotangentSpanOfFamily δ hδ u hu hlog ha)

theorem cotangentQuotientConnection_mk (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (z : CotangentSpace R) :
    cotangentQuotientConnection δ hδ u hu hlog (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cotangentDerivationMap δ hδ z) :=
  descendAddHomAlongSurjective_apply _ _ _ _ z

theorem cotangentQuotientConnection_toCotangentQuotient (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (x : maximalIdeal R) : cotangentQuotientConnection δ hδ u hu hlog (toCotangentQuotient u hu x) = toCotangentQuotient u hu (derivationRestrictMaximalIdeal δ hδ x) := by
  rw [toCotangentQuotient_apply, cotangentQuotientConnection_mk, cotangentDerivationMap_toCotangent]; rfl

theorem cotangentQuotientConnection_smul (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (c : ResidueField R) (w : CotangentQuotient u hu) :
    cotangentQuotientConnection δ hδ u hu hlog (c • w) = residueDerivation δ hδ c • w + c • cotangentQuotientConnection δ hδ u hu hlog w := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ w
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, cotangentQuotientConnection_mk, cotangentQuotientConnection_mk, cotangentDerivationMap_smul,
    Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]

end Nsp

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing DirectSum

section Grading

variable {R Ξ : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup Ξ] [DecidableEq Ξ]
  (𝒜 : Ξ → AddSubgroup R) [GradedRing 𝒜]

theorem sub_decompose_zero_mem_maximalIdeal (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) (x : R) :
    x - (decompose 𝒜 x 0 : R) ∈ maximalIdeal R := by
  classical
  have hx := sum_support_decompose 𝒜 x
  set s := DFinsupp.support (decompose 𝒜 x) with hs
  have key : x - (decompose 𝒜 x 0 : R) = ∑ i ∈ s.erase 0, (decompose 𝒜 x i : R) := by
    by_cases h0 : (0 : Ξ) ∈ s
    · rw [← Finset.add_sum_erase s _ h0] at hx
      exact sub_eq_of_eq_add' hx.symm
    · have hz : decompose 𝒜 x 0 = 0 := DFinsupp.notMem_support_iff.mp h0
      rw [hz, Finset.erase_eq_of_notMem h0, hx]
      simp
  rw [key]
  exact Ideal.sum_mem _ fun i hi => hm i (Finset.ne_of_mem_erase hi) _ (decompose 𝒜 x i).2

theorem decompose_mem_maximalIdeal_of_mem (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) {x : R}
    (hx : x ∈ maximalIdeal R) (i : Ξ) : (decompose 𝒜 x i : R) ∈ maximalIdeal R := by
  by_cases hi : i = 0
  · subst hi
    have := Ideal.sub_mem _ hx (sub_decompose_zero_mem_maximalIdeal 𝒜 hm x)
    rwa [sub_sub_cancel] at this
  · exact hm i hi _ (decompose 𝒜 x i).2

theorem isHomogeneous_maximalIdeal (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) :
    (maximalIdeal R).IsHomogeneous 𝒜 := by
  intro i x hx
  exact decompose_mem_maximalIdeal_of_mem 𝒜 hm hx i

theorem isHomogeneous_maximalIdeal_sq_sup_span (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) {s : ℕ} (u : Fin s → R)
    (hu𝒜 : ∀ i, ∃ χ, u i ∈ 𝒜 χ) :
    (maximalIdeal R ^ 2 ⊔ Ideal.span (Set.range u)).IsHomogeneous 𝒜 := by
  refine Ideal.IsHomogeneous.sup ?_ (Ideal.homogeneous_span 𝒜 _ ?_)
  · rw [pow_two]
    exact (isHomogeneous_maximalIdeal 𝒜 hm).mul (isHomogeneous_maximalIdeal 𝒜 hm)
  · rintro _ ⟨i, rfl⟩
    exact hu𝒜 i

noncomputable def cotangentQuotientGradedPiece {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (χ : Ξ) :
    Submodule (ResidueField R) (CotangentQuotient u hu) :=
  Submodule.span (ResidueField R) (toCotangentQuotient u hu '' {x | (x : R) ∈ 𝒜 χ})

theorem residue_eq_residue_decompose_zero (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) (h : R) :
    residue R h = residue R (decompose 𝒜 h 0 : R) := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact sub_decompose_zero_mem_maximalIdeal 𝒜 hm h

theorem mem_cotangentQuotientGradedPiece_iff (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) {s : ℕ} (u : Fin s → R)
    (hu : ∀ i, u i ∈ maximalIdeal R) (χ : Ξ) (w : CotangentQuotient u hu) :
    w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ ↔ ∃ x : maximalIdeal R, (x : R) ∈ 𝒜 χ ∧ toCotangentQuotient u hu x = w := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨x, hx, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add w w' _ _ hw hw' =>
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨x', hx', rfl⟩ := hw'
      exact ⟨x + x', add_mem hx hx', map_add _ _ _⟩
    | smul c w _ hw =>
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨h, rfl⟩ := residue_surjective c
      refine ⟨(decompose 𝒜 h 0 : R) • x, ?_, ?_⟩
      · have := SetLike.GradedMul.mul_mem (decompose 𝒜 h 0).2 hx
        rwa [zero_add] at this
      · rw [toCotangentQuotient_smul, ← residue_eq_residue_decompose_zero 𝒜 hm]
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, hx, rfl⟩

theorem isInternal_cotangentQuotientGradedPiece (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R) {s : ℕ} (u : Fin s → R)
    (hu : ∀ i, u i ∈ maximalIdeal R) (hu𝒜 : ∀ i, ∃ χ, u i ∈ 𝒜 χ) :
    DirectSum.IsInternal (cotangentQuotientGradedPiece 𝒜 u hu) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have hx : ∀ χ, ∃ x : maximalIdeal R, (x : R) ∈ 𝒜 χ ∧ toCotangentQuotient u hu x = (w χ : CotangentQuotient u hu) :=
      fun χ => (mem_cotangentQuotientGradedPiece_iff 𝒜 hm u hu χ _).mp (w χ).2
    choose x hx𝒜 hxw using hx
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hw
    have hw2 : toCotangentQuotient u hu (∑ χ ∈ w.support, x χ) = 0 := by
      rw [map_sum]
      simp only [hxw]
      exact hw
    rw [toCotangentQuotient_eq_zero_iff] at hw2
    refine DFinsupp.ext fun χ0 => Subtype.ext ?_
    have hJ := isHomogeneous_maximalIdeal_sq_sup_span 𝒜 hm u hu𝒜 χ0 hw2
    have hc : ∀ χ ∈ w.support, (decompose 𝒜 (x χ : R) χ0 : R) = if χ = χ0 then (x χ : R) else 0 := by
      intro χ _
      split_ifs with h
      · subst h; exact decompose_of_mem_same 𝒜 (hx𝒜 _)
      · exact decompose_of_mem_ne 𝒜 (hx𝒜 _) h
    rw [Submodule.coe_sum, decompose_sum, DFinsupp.finsetSum_apply, AddSubgroup.val_finsetSum,
      Finset.sum_congr rfl hc, Finset.sum_ite_eq'] at hJ
    by_cases h0 : χ0 ∈ w.support
    · rw [if_pos h0] at hJ
      have : toCotangentQuotient u hu (x χ0) = 0 := (toCotangentQuotient_eq_zero_iff u hu _).mpr hJ
      rw [hxw] at this
      simpa using this
    · have : w χ0 = 0 := DFinsupp.notMem_support_iff.mp h0
      simp [this]
  · intro v
    obtain ⟨x, rfl⟩ := toCotangentQuotient_surjective u hu v
    let y : Ξ → maximalIdeal R := fun i => ⟨decompose 𝒜 (x : R) i, decompose_mem_maximalIdeal_of_mem 𝒜 hm x.2 i⟩
    refine ⟨∑ i ∈ (decompose 𝒜 (x : R)).support, DirectSum.of (fun i => cotangentQuotientGradedPiece 𝒜 u hu i) i
      ⟨toCotangentQuotient u hu (y i), (mem_cotangentQuotientGradedPiece_iff 𝒜 hm u hu i _).mpr ⟨y i, (decompose 𝒜 (x : R) i).2, rfl⟩⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    rw [← map_sum]
    congr 1
    ext
    rw [Submodule.coe_sum]
    exact sum_support_decompose 𝒜 (x : R)

theorem cotangentQuotientConnection_mem_gradedPiece {k : Type*} [CommRing k] [Algebra k R]
    (hm : ∀ χ ≠ 0, ∀ x ∈ 𝒜 χ, x ∈ maximalIdeal R)
    (δ : Derivation k R R) (hδ : ∀ x ∈ maximalIdeal R, δ x ∈ maximalIdeal R)
    {s : ℕ} (u : Fin s → R) (hu : ∀ i, u i ∈ maximalIdeal R) (hlog : ∀ i, ∃ a, δ (u i) = a * u i)
    (ξ : Ξ) (hξ : ∀ χ, ∀ x ∈ 𝒜 χ, δ x ∈ 𝒜 (χ + ξ)) {χ : Ξ} {w : CotangentQuotient u hu}
    (hw : w ∈ cotangentQuotientGradedPiece 𝒜 u hu χ) : cotangentQuotientConnection δ hδ u hu hlog w ∈ cotangentQuotientGradedPiece 𝒜 u hu (χ + ξ) := by
  obtain ⟨x, hx, rfl⟩ := (mem_cotangentQuotientGradedPiece_iff 𝒜 hm u hu χ w).mp hw
  rw [cotangentQuotientConnection_toCotangentQuotient]
  exact (mem_cotangentQuotientGradedPiece_iff 𝒜 hm u hu _ _).mpr ⟨_, hξ χ x hx, rfl⟩

end Grading

end Foliation.Curves.LocalToGlobal
