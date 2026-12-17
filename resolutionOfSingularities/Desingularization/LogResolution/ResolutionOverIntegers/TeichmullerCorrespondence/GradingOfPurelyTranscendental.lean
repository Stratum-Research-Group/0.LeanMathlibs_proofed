import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightPolynomials
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

namespace JouanolouTrick
section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] {jj M : ℕ} (G : TorusGrading Λ K jj) (d : Fin M → Fin jj → ℤ) (z : Fin M → K₁)

def weightPiece (l : Fin jj → ℤ) : Submodule Λ K₁ where
  carrier := {x | ∃ δ, ∃ q ∈ weightPolynomials G d δ, q ≠ 0 ∧ ∃ p ∈ weightPolynomials G d (l + δ), aeval z q * x = aeval z p}
  add_mem' := by
    rintro x y ⟨δ, q, hq, hq0, p, hp, hx⟩ ⟨δ', q', hq', hq0', p', hp', hy⟩
    refine ⟨δ + δ', q * q', mul_mem_weightPolynomials G d hq hq', mul_ne_zero hq0 hq0', p * q' + q * p', ?_, ?_⟩
    · exact Submodule.add_mem _ (mem_weightPolynomials_of_eq G d (by abel) (mul_mem_weightPolynomials G d hp hq'))
        (mem_weightPolynomials_of_eq G d (by abel) (mul_mem_weightPolynomials G d hq hp'))
    · simp only [map_mul, map_add]
      rw [← hx, ← hy]; ring
  zero_mem' := ⟨0, 1, one_mem_weightPolynomials G d, one_ne_zero, 0, Submodule.zero_mem _, by simp⟩
  smul_mem' := by
    rintro c x ⟨δ, q, hq, hq0, p, hp, hx⟩
    refine ⟨δ, q, hq, hq0, c • p, Submodule.smul_mem _ c hp, ?_⟩
    rw [AlgHom.map_smul_of_tower, mul_smul_comm, hx]

theorem prod_mem_weightPolynomials {ι : Type*} (s : Finset ι) (δ : ι → Fin jj → ℤ) (q : ι → MvPolynomial (Fin M) K)
    (h : ∀ i ∈ s, q i ∈ weightPolynomials G d (δ i)) : ∏ i ∈ s, q i ∈ weightPolynomials G d (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weightPolynomials G d
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightPolynomials G d (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end
end JouanolouTrick

theorem gradingExtendsToPurelyTranscendental (Λ : Type u) [CommRing Λ] : GradingExtendsToPurelyTranscendental Λ := by
  intro K _ _ _ jj G K₁ _ _ _ _ M z d hz hadj
  classical
  have hinj : Function.Injective (aeval z : MvPolynomial (Fin M) K →ₐ[K] K₁) := hz
  have hΦ0 : ∀ q : MvPolynomial (Fin M) K, q ≠ 0 → aeval z q ≠ 0 := fun q hq h => hq (hinj (by rw [h, map_zero]))
  let pc₁ := JouanolouTrick.weightPiece G d z
  have hmul : ∀ l l' x y, x ∈ pc₁ l → y ∈ pc₁ l' → x * y ∈ pc₁ (l + l') := by
    rintro l l' x y ⟨δ, q, hq, hq0, p, hp, hx⟩ ⟨δ', q', hq', hq0', p', hp', hy⟩
    refine ⟨δ + δ', q * q', JouanolouTrick.mul_mem_weightPolynomials G d hq hq', mul_ne_zero hq0 hq0', p * p',
      JouanolouTrick.mem_weightPolynomials_of_eq G d (by abel) (JouanolouTrick.mul_mem_weightPolynomials G d hp hp'), ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]; ring
  have hone : (1 : K₁) ∈ pc₁ 0 := ⟨0, 1, JouanolouTrick.one_mem_weightPolynomials G d, one_ne_zero, 1,
    JouanolouTrick.mem_weightPolynomials_of_eq G d (by simp) (JouanolouTrick.one_mem_weightPolynomials G d), by simp⟩
  have hinv : ∀ l x, x ∈ pc₁ l → x⁻¹ ∈ pc₁ (-l) := by
    rintro l x ⟨δ, q, hq, hq0, p, hp, hx⟩
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact Submodule.zero_mem _
    · have hp0 : p ≠ 0 := by
        rintro rfl
        rw [map_zero] at hx
        exact mul_ne_zero (hΦ0 q hq0) hx0 hx
      refine ⟨l + δ, p, hp, hp0, q, JouanolouTrick.mem_weightPolynomials_of_eq G d (by abel) hq, ?_⟩
      rw [← hx, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  have hup : ∀ (l : Fin jj → ℤ) (f : K), f ∈ G.pc l → algebraMap K K₁ f ∈ pc₁ l := fun l f hf =>
    ⟨0, 1, JouanolouTrick.one_mem_weightPolynomials G d, one_ne_zero, C f, JouanolouTrick.mem_weightPolynomials_of_eq G d (by simp) (JouanolouTrick.C_mem_weightPolynomials G d hf),
      by simp⟩
  have hzd : ∀ i, z i ∈ pc₁ (d i) := fun i =>
    ⟨0, 1, JouanolouTrick.one_mem_weightPolynomials G d, one_ne_zero, X i, JouanolouTrick.mem_weightPolynomials_of_eq G d (by simp) (JouanolouTrick.X_mem_weightPolynomials G d i),
      by simp⟩
  have hindep : iSupIndep pc₁ := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 e he
    have hv' : ∀ i ∈ s, ∃ δ, ∃ q ∈ JouanolouTrick.weightPolynomials G d δ, q ≠ 0 ∧ ∃ p ∈ JouanolouTrick.weightPolynomials G d (i + δ),
        aeval z q * v i = aeval z p := fun i hi => hv i hi
    choose! δ q hq hq0 p hp hx using hv'
    let Δ := ∑ i ∈ s, δ i
    let D := ∏ i ∈ s, q i
    have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i hi => hq0 i hi)
    let r : (Fin jj → ℤ) → MvPolynomial (Fin M) K := fun i => p i * ∏ j ∈ s.erase i, q j
    have hr : ∀ i ∈ s, r i ∈ JouanolouTrick.weightPolynomials G d (i + Δ) := by
      intro i hi
      have h1 := JouanolouTrick.prod_mem_weightPolynomials G d (s.erase i) δ q (fun j hj => hq j (Finset.mem_of_mem_erase hj))
      have h2 := JouanolouTrick.mul_mem_weightPolynomials G d (hp i hi) h1
      refine JouanolouTrick.mem_weightPolynomials_of_eq G d ?_ h2
      show i + δ i + ∑ j ∈ s.erase i, δ j = i + ∑ j ∈ s, δ j
      rw [← Finset.add_sum_erase s δ hi]; abel
    have hrΦ : ∀ i ∈ s, aeval z (r i) = aeval z D * v i := by
      intro i hi
      show aeval z (p i * ∏ j ∈ s.erase i, q j) = aeval z (∏ i ∈ s, q i) * v i
      rw [← Finset.mul_prod_erase s q hi, map_mul, map_mul, ← hx i hi]; ring
    have hsum : ∑ i ∈ s, r i = 0 := hinj (by
      rw [map_sum, Finset.sum_congr rfl hrΦ, ← Finset.mul_sum, hv0, mul_zero, map_zero])
    have hPi : iSupIndep (fun i => JouanolouTrick.weightPolynomials G d (i + Δ)) :=
      (JouanolouTrick.iSupIndep_weightPolynomials G d).comp (f := fun i => i + Δ) (add_left_injective Δ)
    have hre := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 hPi s r hr hsum e he
    have h := hrΦ e he
    rw [hre, map_zero] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hΦ0 D hD0)
  let Bp : Submodule Λ K₁ := ⨆ m, pc₁ m
  have hBmul : ∀ x ∈ Bp, ∀ y ∈ Bp, x * y ∈ Bp := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ Bp) hx (fun m x' hx' => ?_) (by simp)
      (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
    refine Submodule.iSup_induction _ (motive := fun y => x' * y ∈ Bp) hy (fun m' y' hy' => ?_) (by simp)
      (fun a b ha hb => by rw [mul_add]; exact add_mem ha hb)
    exact Submodule.mem_iSup_of_mem (m + m') (hmul m m' x' y' hx' hy')
  have hupB : ∀ a ∈ ⨆ l, G.pc l, algebraMap K K₁ a ∈ Bp := by
    intro a ha
    refine Submodule.iSup_induction _ (motive := fun a => algebraMap K K₁ a ∈ Bp) ha (fun l a ha => ?_) (by simp)
      (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    exact Submodule.mem_iSup_of_mem l (hup l a ha)
  have h1B : (1 : K₁) ∈ Bp := Submodule.mem_iSup_of_mem 0 hone
  let L : IntermediateField K K₁ :=
    { carrier := {x | ∃ a ∈ Bp, ∃ b ∈ Bp, b ≠ 0 ∧ x = a / b}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * c, hBmul a ha c hc, b * d, hBmul b hb d hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, h1B, 1, h1B, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
        exact ⟨a * d + b * c, add_mem (hBmul a ha d hd) (hBmul b hb c hc), b * d, hBmul b hb d hd,
          mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
      zero_mem' := ⟨0, zero_mem _, 1, h1B, one_ne_zero, by simp⟩
      algebraMap_mem' := by
        intro r
        obtain ⟨a, ha, b, hb, hb0, hr⟩ := G.frac r
        exact ⟨_, hupB a ha, _, hupB b hb, (map_ne_zero _).2 hb0, by rw [hr, map_div₀]⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
        by_cases ha0 : a = 0
        · exact ⟨0, zero_mem _, 1, h1B, one_ne_zero, by simp [ha0]⟩
        · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
  have hzL : Set.range z ⊆ L := by
    rintro _ ⟨i, rfl⟩
    exact ⟨z i, Submodule.mem_iSup_of_mem (d i) (hzd i), 1, h1B, one_ne_zero, by simp⟩
  refine ⟨{ pc := pc₁, one := hone, mul := hmul, inv := hinv, indep := hindep, frac := ?_ }, hup, hzd⟩
  intro x
  have h1 : IntermediateField.adjoin K (Set.range z) ≤ L := IntermediateField.adjoin_le_iff.2 hzL
  rw [hadj] at h1
  exact h1 IntermediateField.mem_top

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
