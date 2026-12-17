import Foliation.AllRanks.Local.Splitting.SplittingUniqueness

universe u

namespace Foliation.AllRanks.Local.Splitting

open Splitting
open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement Matrix Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nablaVec_vecMul_gauge (D : Derivation k Ω Ω) {n : ℕ} (B P : Matrix (Fin n) (Fin n) Ω) (hP : IsUnit P.det)
    (c : Fin n → Ω) : nablaVec D B (c ᵥ* P) = nablaVec D (Statement.gaugeTransform D B P) c ᵥ* P := by
  have hGP : Statement.gaugeTransform D B P * P = entrywiseDeriv D P + P * B := gauge_mul_eq_entrywiseDeriv_add D B P hP
  have e1 : (fun j => D ((c ᵥ* P) j)) = (fun j => D (c j)) ᵥ* P + c ᵥ* entrywiseDeriv D P := by
    ext j
    simp only [Matrix.vecMul, dotProduct, _root_.map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply, entrywiseDeriv,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
  unfold nablaVec
  rw [e1, Matrix.add_vecMul, Matrix.vecMul_vecMul c (Statement.gaugeTransform D B P) P, hGP, Matrix.vecMul_add, Matrix.vecMul_vecMul]
  abel

theorem isResidueSplitting_transport {K : IntermediateField k Ω} {F : MonomialFrame K} (D : Derivation k Ω Ω) {s : ℝ} {n : ℕ}
    (B P : Matrix (Fin n) (Fin n) Ω) (hP : IsUnit P.det) (P₁ P₂ : Polynomial Ω) (N₁ N₂ : Submodule Ω (Fin n → Ω))
    (h : IsResidueSplitting F D (Statement.gaugeTransform D B P) 1 s P₁ P₂ N₁ N₂) :
    IsResidueSplitting F D B P s P₁ P₂ (N₁.map (Matrix.vecMulLinear P)) (N₂.map (Matrix.vecMulLinear P)) := by
  classical
  obtain ⟨hcompl, hs1, hs2, hlat, hres⟩ := h
  let e : (Fin n → Ω) ≃ₗ[Ω] (Fin n → Ω) :=
    { Matrix.vecMulLinear P with
      invFun := fun w => w ᵥ* P⁻¹
      left_inv := fun c => by
        show (c ᵥ* P) ᵥ* P⁻¹ = c
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one]
      right_inv := fun w => by
        show (w ᵥ* P⁻¹) ᵥ* P = w
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P hP, Matrix.vecMul_one] }
  have hmap : ∀ N : Submodule Ω (Fin n → Ω), N.map (Matrix.vecMulLinear P) = N.map (e : (Fin n → Ω) →ₗ[Ω] _) := fun N => rfl
  have hmem : ∀ (N : Submodule Ω (Fin n → Ω)) w, w ∈ N.map (Matrix.vecMulLinear P) ↔ w ᵥ* P⁻¹ ∈ N := by
    intro N w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP] using hc
    · intro hw
      exact ⟨_, hw, by simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P hP]⟩
  have hback : ∀ c : Fin n → Ω, (c ᵥ* P) ᵥ* P⁻¹ = c := fun c => by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one]
  have hfwd : ∀ w : Fin n → Ω, (w ᵥ* P⁻¹) ᵥ* P = w := fun w => by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P hP, Matrix.vecMul_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Submodule.disjoint_def.2 fun w h1 h2 => ?_, ?_⟩
    · rw [hmem] at h1 h2
      have := (Submodule.disjoint_def.1 hcompl.1) _ h1 h2
      rw [← hfwd w, this, Matrix.zero_vecMul]
    · rw [codisjoint_iff, eq_top_iff]
      intro w _
      have hw : w ᵥ* P⁻¹ ∈ N₁ ⊔ N₂ := by rw [hcompl.2.eq_top]; exact Submodule.mem_top
      obtain ⟨c₁, hc₁, c₂, hc₂, hsum⟩ := Submodule.mem_sup.1 hw
      rw [← hfwd w, ← hsum, Matrix.add_vecMul]
      exact Submodule.add_mem_sup ((hmem _ _).2 (by rw [hback]; exact hc₁)) ((hmem _ _).2 (by rw [hback]; exact hc₂))
  · intro w hw
    rw [hmem] at hw ⊢
    rw [← hfwd w, nablaVec_vecMul_gauge D B P hP, hback]
    exact hs1 _ hw
  · intro w hw
    rw [hmem] at hw ⊢
    rw [← hfwd w, nablaVec_vecMul_gauge D B P hP, hback]
    exact hs2 _ hw
  · intro w hw
    have hc : MemRowLattice 1 (w ᵥ* P⁻¹) := (memRowLattice_one _).2 hw
    obtain ⟨c₁, hc₁, c₂, hc₂, hl₁, hl₂, hsum⟩ := hlat _ hc
    refine ⟨c₁ ᵥ* P, (hmem _ _).2 (by rw [hback]; exact hc₁), c₂ ᵥ* P, (hmem _ _).2 (by rw [hback]; exact hc₂),
      ?_, ?_, ?_⟩
    · show IsIntegralVector _; rw [hback]; exact (memRowLattice_one _).1 hl₁
    · show IsIntegralVector _; rw [hback]; exact (memRowLattice_one _).1 hl₂
    · rw [← Matrix.add_vecMul, ← hsum, hfwd]
  · intro Mi Pi' hMi
    have key : ∀ Ni : Submodule Ω (Fin n → Ω), (Mi = Ni.map (Matrix.vecMulLinear P)) →
        (∀ w ∈ Ni, MemRowLattice 1 w → IsInMaximalIdealVector ((w ᵥ* (1 : Matrix (Fin n) (Fin n) Ω)⁻¹) ᵥ*
          aeval (F.valuePow (-s) • Statement.gaugeTransform D (Statement.gaugeTransform D B P) 1) Pi')) →
        (∀ c : Fin n → Ω, IsIntegralVector c → IsInMaximalIdealVector (c ᵥ* aeval (F.valuePow (-s) • Statement.gaugeTransform D (Statement.gaugeTransform D B P) 1) Pi') →
          ∃ w ∈ Ni, MemRowLattice 1 w ∧ IsInMaximalIdealVector (w ᵥ* (1 : Matrix (Fin n) (Fin n) Ω)⁻¹ - c)) →
        (∀ w ∈ Mi, MemRowLattice P w → IsInMaximalIdealVector ((w ᵥ* P⁻¹) ᵥ* aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) Pi')) ∧
        (∀ c : Fin n → Ω, IsIntegralVector c → IsInMaximalIdealVector (c ᵥ* aeval (F.valuePow (-s) • Statement.gaugeTransform D B P) Pi') →
          ∃ w ∈ Mi, MemRowLattice P w ∧ IsInMaximalIdealVector (w ᵥ* P⁻¹ - c)) := by
      intro Ni hNi ha hb
      simp only [inv_one, Matrix.vecMul_one, gauge_one'] at ha hb
      subst hNi
      refine ⟨fun w hw hl => ha _ ((hmem _ _).1 hw) ((memRowLattice_one _).2 hl), fun c hc hsm => ?_⟩
      obtain ⟨w', hw', hl', hs'⟩ := hb c hc hsm
      refine ⟨w' ᵥ* P, (hmem _ _).2 (by rw [hback]; exact hw'), ?_, ?_⟩
      · show IsIntegralVector _; rw [hback]; exact (memRowLattice_one _).1 hl'
      · rw [hback]; exact hs'
    rcases hMi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key N₁ h1 (hres N₁ Pi' (Or.inl ⟨rfl, h2⟩)).1 (hres N₁ Pi' (Or.inl ⟨rfl, h2⟩)).2
    · exact key N₂ h1 (hres N₂ Pi' (Or.inr ⟨rfl, h2⟩)).1 (hres N₂ Pi' (Or.inr ⟨rfl, h2⟩)).2

end Foliation.AllRanks.Local.Splitting

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers DenseTowers SplittingOperator Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem uniqueResidueSplitting_of_latticeSummand (K : IntermediateField k Ω) (F : MonomialFrame K) (h6 : LatticeInterSubspaceSummand Ω) : UniqueResidueSplitting K F := by
  intro hStd D s hlev q B P P₁ P₂ hP hInt _ _ hip1 hip2 _ _ hcop hcong
  obtain ⟨N₁, N₂, hN⟩ := exists_residueSplitting_latticeCoords hStd h6 hlev (Statement.gaugeTransform D B P) hInt P₁ P₂ hip1 hip2 hcop hcong
  have hS := isResidueSplitting_transport D B P hP P₁ P₂ N₁ N₂ hN
  exact ⟨_, _, hS, fun M₁' M₂' h' => residueSplitting_unique hStd h6 hlev B P hP hInt P₁ P₂ hip1 hip2 hcop _ _ M₁' M₂' hS h'⟩

end Foliation.AllRanks.Local.Splitting
