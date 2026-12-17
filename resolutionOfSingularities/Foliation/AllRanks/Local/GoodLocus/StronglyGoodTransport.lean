import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodTransportStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Tr

variable {k O O' : Type u} [Field k] [CommRing O] [Algebra k O] [IsLocalRing O] [CommRing O'] [Algebra k O']
  [IsLocalRing O']

noncomputable def conjDerivation (φ : O ≃ₐ[k] O') (δ : Derivation k O O) : Derivation k O' O' :=
  Derivation.mk' ((φ.toLinearMap.comp (δ : O →ₗ[k] O)).comp φ.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    show φ (δ (φ.symm a * φ.symm b)) = a • φ (δ (φ.symm b)) + b • φ (δ (φ.symm a))
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]

theorem conjDerivation_apply_map (φ : O ≃ₐ[k] O') (δ : Derivation k O O) (a : O) : conjDerivation φ δ (φ a) = φ (δ a) := by
  simp [conjDerivation]

theorem conjDerivation_apply (φ : O ≃ₐ[k] O') (δ : Derivation k O O) (a : O') : conjDerivation φ δ a = φ (δ (φ.symm a)) := by
  simp [conjDerivation]

theorem eq_conjDerivation (φ : O ≃ₐ[k] O') {δ : Derivation k O O} {δ' : Derivation k O' O'}
    (h : ∀ a, δ' (φ a) = φ (δ a)) : δ' = conjDerivation φ δ := by
  ext a
  rw [← φ.apply_symm_apply a, h, conjDerivation_apply_map]

theorem conjDerivation_symm_conjDerivation (φ : O ≃ₐ[k] O') (δ : Derivation k O O) : conjDerivation φ.symm (conjDerivation φ δ) = δ := by
  ext a
  simp [conjDerivation_apply]

theorem conjDerivation_add (φ : O ≃ₐ[k] O') (δ η : Derivation k O O) : conjDerivation φ (δ + η) = conjDerivation φ δ + conjDerivation φ η := by
  ext a; simp [conjDerivation_apply]

theorem conjDerivation_smul (φ : O ≃ₐ[k] O') (c : O) (δ : Derivation k O O) : conjDerivation φ (c • δ) = φ c • conjDerivation φ δ := by
  ext a; simp [conjDerivation_apply]

theorem conjDerivation_sub (φ : O ≃ₐ[k] O') (δ η : Derivation k O O) : conjDerivation φ (δ - η) = conjDerivation φ δ - conjDerivation φ η := by
  ext a; simp [conjDerivation_apply]

theorem conjDerivation_zero (φ : O ≃ₐ[k] O') : conjDerivation φ (0 : Derivation k O O) = 0 := by
  ext a; simp [conjDerivation_apply]

theorem conjDerivation_sum_smul (φ : O ≃ₐ[k] O') {n : ℕ} (c : Fin n → O) (δ : Fin n → Derivation k O O) :
    conjDerivation φ (∑ j, c j • δ j) = ∑ j, φ (c j) • conjDerivation φ (δ j) := by
  classical
  have : ∀ s : Finset (Fin n), conjDerivation φ (∑ j ∈ s, c j • δ j) = ∑ j ∈ s, φ (c j) • conjDerivation φ (δ j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [conjDerivation_zero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, conjDerivation_add, conjDerivation_smul, ih]
  exact this _

theorem algEquiv_apply_mem_maximalIdeal_iff (φ : O ≃ₐ[k] O') (a : O) : φ a ∈ maximalIdeal O' ↔ a ∈ maximalIdeal O := by
  simp only [mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]

theorem comap_maximalIdeal_algEquiv (φ : O ≃ₐ[k] O') : (maximalIdeal O').comap (φ : O →+* O') = maximalIdeal O := by
  ext a; exact algEquiv_apply_mem_maximalIdeal_iff φ a

theorem algEquiv_apply_mem_maximalIdeal_sq_iff (φ : O ≃ₐ[k] O') (a : O) : φ a ∈ maximalIdeal O' ^ 2 ↔ a ∈ maximalIdeal O ^ 2 := by
  have hm : (maximalIdeal O).map φ = maximalIdeal O' := by
    ext y
    rw [Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (algEquiv_apply_mem_maximalIdeal_iff φ x).2 hx
    · intro hy
      exact ⟨φ.symm y, by rw [← algEquiv_apply_mem_maximalIdeal_iff φ, AlgEquiv.apply_symm_apply]; exact hy, by simp⟩
  rw [← hm, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨x, hx, e⟩; rwa [φ.injective e] at hx
  · intro h; exact ⟨a, h, rfl⟩

theorem conjDerivation_mem_maximalIdeal_smul (φ : O ≃ₐ[k] O') {TT : Submodule O (Derivation k O O)}
    {TT' : Submodule O' (Derivation k O' O')} (hT : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT') {Z : Derivation k O O}
    (hZ : Z ∈ maximalIdeal O • TT) : conjDerivation φ Z ∈ maximalIdeal O' • TT' := by
  refine Submodule.smul_induction_on hZ (fun r hr n hn => ?_) (fun x y hx hy => ?_)
  · rw [conjDerivation_smul]; exact Submodule.smul_mem_smul ((algEquiv_apply_mem_maximalIdeal_iff φ r).2 hr) (hT n hn)
  · rw [conjDerivation_add]; exact add_mem hx hy

theorem isStronglyGood_map_algEquiv (φ : O ≃ₐ[k] O') {TT : Submodule O (Derivation k O O)} {TT' : Submodule O' (Derivation k O' O')}
    (hT : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT') (hT' : ∀ δ ∈ TT', conjDerivation φ.symm δ ∈ TT) (h : IsStronglyGood TT) : IsStronglyGood TT' := by
  classical
  obtain ⟨s, c, X, f, a, ⟨hX1, hX2, hX3⟩, ⟨hf1, hf2, hf3⟩, ha, hnil⟩ := h
  have hback : ∀ δ', conjDerivation φ (conjDerivation φ.symm δ') = δ' := fun δ' => by
    have := conjDerivation_symm_conjDerivation φ.symm δ'; rwa [AlgEquiv.symm_symm] at this
  have hsymm : ∀ y : O', φ.symm y ∈ maximalIdeal O ↔ y ∈ maximalIdeal O' := fun y => by
    rw [← algEquiv_apply_mem_maximalIdeal_iff φ, AlgEquiv.apply_symm_apply]
  refine ⟨s, c, fun j => conjDerivation φ (X j), fun i => φ (f i), fun j i l => φ (a j i l), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro j
    refine ⟨hT _ (hX1 j).1, fun y => ?_⟩
    rw [conjDerivation_apply, algEquiv_apply_mem_maximalIdeal_iff]; exact (hX1 j).2 _
  · intro Y' hY'
    obtain ⟨b, hb⟩ := hX2 (conjDerivation φ.symm Y') ⟨hT' _ hY'.1, fun y => by
      rw [conjDerivation_apply, AlgEquiv.symm_symm, hsymm]; exact hY'.2 _⟩
    refine ⟨fun j => φ (b j), ?_⟩
    have := conjDerivation_mem_maximalIdeal_smul φ hT hb
    rwa [conjDerivation_sub, conjDerivation_sum_smul, hback] at this
  · intro b' hb' j
    have := conjDerivation_mem_maximalIdeal_smul φ.symm hT' hb'
    rw [conjDerivation_sum_smul] at this
    simp only [conjDerivation_symm_conjDerivation] at this
    have := hX3 _ this j
    rwa [hsymm] at this
  · intro i
    refine ⟨(algEquiv_apply_mem_maximalIdeal_iff φ _).2 (hf1 i).1, fun X' hX' => ?_⟩
    rw [← hback X', conjDerivation_apply_map, algEquiv_apply_mem_maximalIdeal_iff]
    exact (hf1 i).2 _ (hT' _ hX')
  · intro g' hg'
    obtain ⟨b, hb⟩ := hf2 (φ.symm g') ⟨(hsymm _).2 hg'.1, fun Y hY => by
      have := hg'.2 _ (hT Y hY)
      rwa [conjDerivation_apply, algEquiv_apply_mem_maximalIdeal_iff] at this⟩
    refine ⟨fun i => φ (b i), ?_⟩
    have := (algEquiv_apply_mem_maximalIdeal_sq_iff φ _).2 hb
    simpa [map_sub, map_sum, map_mul] using this
  · intro b' hb' i
    have : φ.symm (∑ i, b' i * φ (f i)) ∈ maximalIdeal O ^ 2 := by
      rw [← algEquiv_apply_mem_maximalIdeal_sq_iff φ, AlgEquiv.apply_symm_apply]; exact hb'
    simp only [map_sum, map_mul, AlgEquiv.symm_apply_apply] at this
    rw [← hsymm]; exact hf3 _ this i
  · intro j i
    rw [conjDerivation_apply_map]
    have := (algEquiv_apply_mem_maximalIdeal_sq_iff φ _).2 (ha j i)
    simpa [map_sub, map_sum, map_mul] using this
  · intro cv' hcv' hn
    let ρ : ResidueField O ≃+* ResidueField O' := ResidueField.mapEquiv (φ : O ≃+* O')
    let ψ : AlgebraicClosure (ResidueField O) ≃+* AlgebraicClosure (ResidueField O') :=
      IsAlgClosure.equivOfEquiv (AlgebraicClosure (ResidueField O)) (AlgebraicClosure (ResidueField O')) ρ
    refine hnil (fun j => ψ.symm (cv' j)) (fun h0 => hcv' (funext fun j => by
      have := congrFun h0 j; simpa using this)) ?_
    have hres : ∀ z : O, ψ (algebraMap (ResidueField O) _ (residue O z)) =
        algebraMap (ResidueField O') _ (residue O' (φ z)) := fun z => by
      rw [IsAlgClosure.equivOfEquiv_algebraMap]; rfl
    have e : (ψ : AlgebraicClosure (ResidueField O) →+* AlgebraicClosure (ResidueField O')).mapMatrix
        (∑ j, ψ.symm (cv' j) • Matrix.of (fun i l : Fin c =>
          algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) =
        ∑ j, cv' j • Matrix.of (fun i l : Fin c =>
          algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O')) (residue O' (φ (a j i l)))) := by
      ext i l
      simp [Matrix.sum_apply, hres]
    rw [← e] at hn
    obtain ⟨N, hN⟩ := hn
    refine ⟨N, ?_⟩
    rw [← map_pow] at hN
    have h0 : (ψ : AlgebraicClosure (ResidueField O) →+* AlgebraicClosure (ResidueField O')).mapMatrix
        (0 : Matrix (Fin c) (Fin c) (AlgebraicClosure (ResidueField O))) = 0 := map_zero _
    exact Matrix.map_injective ψ.injective (hN.trans h0.symm)

end Tr

theorem isStronglyGood_transport_algEquiv : StronglyGoodTransport.{u} := by
  intro k O O' _ _ _ _ _ _ _ φ TT TT' h1 h2
  have hT : ∀ δ ∈ TT, conjDerivation φ δ ∈ TT' := fun δ hδ => by
    obtain ⟨δ', hδ', e⟩ := h1 δ hδ
    rwa [← eq_conjDerivation φ e]
  have hT' : ∀ δ' ∈ TT', conjDerivation φ.symm δ' ∈ TT := fun δ' hδ' => by
    obtain ⟨δ, hδ, e⟩ := h2 δ' hδ'
    rw [eq_conjDerivation φ e, conjDerivation_symm_conjDerivation]; exact hδ
  refine ⟨isStronglyGood_map_algEquiv φ hT hT', isStronglyGood_map_algEquiv φ.symm hT' fun δ hδ => ?_⟩
  rw [AlgEquiv.symm_symm]; exact hT δ hδ

end Foliation.AllRanks.Local.GoodLocus
