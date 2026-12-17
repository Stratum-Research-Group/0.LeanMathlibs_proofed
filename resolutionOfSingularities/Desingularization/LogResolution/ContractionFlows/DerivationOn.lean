import Desingularization.LogResolution.ContractionFlows.ClosedUnitBallSeries
import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open Polynomial Matrix

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

section
variable {M P : Type u} [Field M] [Field P] (φ : M →+* P)

structure IsDerivationOn (N : Subfield M) (d : M → P) : Prop where
  add : ∀ x ∈ N, ∀ y ∈ N, d (x + y) = d x + d y
  mul : ∀ x ∈ N, ∀ y ∈ N, d (x * y) = φ x * d y + φ y * d x

variable {φ} {N : Subfield M} {d : M → P}

lemma IsDerivationOn.map_zero (h : IsDerivationOn φ N d) : d 0 = 0 := by
  have := h.add 0 N.zero_mem 0 N.zero_mem; simpa using this

lemma IsDerivationOn.apply_one (h : IsDerivationOn φ N d) : d 1 = 0 := by
  have := h.mul 1 N.one_mem 1 N.one_mem; simp at this; linear_combination this

lemma IsDerivationOn.apply_pow (h : IsDerivationOn φ N d) {x : M} (hx : x ∈ N) (n : ℕ) :
    d (x ^ n) = (n : P) * φ x ^ (n - 1) * d x := by
  induction n with
  | zero => simp [h.apply_one]
  | succ n ih =>
    rw [pow_succ, h.mul _ (N.pow_mem hx n) _ hx, ih, map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

lemma IsDerivationOn.map_sum (h : IsDerivationOn φ N d) {ι : Type*} (s : Finset ι) (f : ι → M) (hf : ∀ i ∈ s, f i ∈ N) :
    d (∑ i ∈ s, f i) = ∑ i ∈ s, d (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h.add _ (hf a (Finset.mem_insert_self a s)) _ (N.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end

section
variable {k M P : Type u} [Field k] [Field M] [Algebra k M] [Field P] {φ : M →+* P}
  {B : IntermediateField k M}

theorem derivation_eq_zero_of_isRelativePBasis {p : ℕ} [hp : Fact p.Prime] [CharP M p] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → M} (hsep : FiberSystems.IsRelativePBasis B y) {N : Subfield M} (hN : N = ⊤)
    (hBN : ∀ b ∈ B, b ∈ N) (hyN : ∀ s, y s ∈ N) {d : M → P} (h : IsDerivationOn φ N d)
    (hdB : ∀ b ∈ B, d b = 0) (hdy : ∀ s, d (y s) = 0) : ∀ x ∈ N, d x = 0 := by
  subst hN
  obtain ⟨l, tb, hBt, hpb⟩ := hsep
  haveI : ExpChar M p := ExpChar.prime hp.out
  have hpb' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y) := by
    have := (Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_iff_isPBasis_ringExpChar _).1 hpb
    rwa [ringExpChar.eq M p] at this
  have hP : (p : P) = 0 := by rw [← map_natCast φ p, CharP.cast_eq_zero, map_zero]
  have hgen : ∀ i, d (Sum.elim tb y i) = 0 := by
    rintro (i | s)
    · exact hdB _ (by rw [hBt]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    · exact hdy s
  have hprod : ∀ (s : Finset (Fin l ⊕ σ)) (I : Fin l ⊕ σ → Fin p),
      d (∏ i ∈ s, Sum.elim tb y i ^ (I i : ℕ)) = 0 := by
    intro s I
    induction s using Finset.induction_on with
    | empty => simp [h.apply_one]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, h.mul _ trivial _ trivial, ih, h.apply_pow trivial, hgen]; simp
  intro x _
  obtain ⟨a, ha, -⟩ := hpb' x
  rw [ha, h.map_sum _ _ (fun _ _ => trivial)]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [h.mul _ trivial _ trivial, hprod, h.apply_pow trivial, hP]; simp

variable {m : ℕ}

def derivationMatrix (y : Fin m → M) (δ : Fin m → M → P) : Matrix (Fin m) (Fin m) P := Matrix.of fun b l => δ l (y b)

variable {y : Fin m → M} {δ : Fin m → M → P}

theorem exists_eq_sum_mul_of_isDerivationOn {p : ℕ} [Fact p.Prime] [CharP M p] (hsep : FiberSystems.IsRelativePBasis B y) (hδ : ∀ l, IsDerivationOn φ ⊤ (δ l))
    (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivationMatrix y δ).det ≠ 0) {N : Subfield M} (hN : N = ⊤) (hBN : ∀ b ∈ B, b ∈ N) (hyN : ∀ s, y s ∈ N)
    {e : M → P} (he : IsDerivationOn φ N e) (heB : ∀ b ∈ B, e b = 0) :
    ∃ w : Fin m → P, ∀ x ∈ N, e x = ∑ l, w l * δ l x := by
  set A := derivationMatrix y δ with hAdef
  set w := A⁻¹ *ᵥ (fun b => e (y b)) with hw
  have hAw : A *ᵥ w = fun b => e (y b) := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hA), Matrix.one_mulVec]
  refine ⟨w, fun x hx => ?_⟩
  have hd : IsDerivationOn φ N (fun x => e x - ∑ l, w l * δ l x) := by
    constructor
    · intro x hx y hy
      rw [he.add x hx y hy]
      simp only [(hδ _).add x trivial y trivial, mul_add, Finset.sum_add_distrib]; ring
    · intro x hx y hy
      rw [he.mul x hx y hy]
      simp only [(hδ _).mul x trivial y trivial, mul_add, Finset.sum_add_distrib, mul_sub,
        Finset.mul_sum]
      ring_nf
  have := derivation_eq_zero_of_isRelativePBasis hsep hN hBN hyN hd (fun b hb => by simp [heB b hb, hδB _ b hb])
    (fun s => by
      have := congrFun hAw s
      simp only [Matrix.mulVec, dotProduct, hAdef, derivationMatrix, Matrix.of_apply] at this
      simp only [sub_eq_zero]; rw [← this]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _) x hx
  exact sub_eq_zero.1 this

noncomputable def gradientCoords (y : Fin m → M) (δ : Fin m → M → P) (f : M) : Fin m → P := ((derivationMatrix y δ).transpose)⁻¹ *ᵥ fun l => δ l f

lemma apply_eq_sum_gradientCoords_mul (hA : (derivationMatrix y δ).det ≠ 0) (f : M) (l : Fin m) :
    δ l f = ∑ b, gradientCoords y δ f b * δ l (y b) := by
  have hU : IsUnit ((derivationMatrix y δ).transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hA
  have h : (derivationMatrix y δ).transpose *ᵥ gradientCoords y δ f = fun l => δ l f := by
    rw [gradientCoords, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  have := congrFun h l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, derivationMatrix, Matrix.of_apply] at this
  rw [← this]; exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem isDerivationOn_eq_sum_gradientCoords_mul {p : ℕ} [Fact p.Prime] [CharP M p] (hsep : FiberSystems.IsRelativePBasis B y) (hδ : ∀ l, IsDerivationOn φ ⊤ (δ l))
    (hδB : ∀ l, ∀ b ∈ B, δ l b = 0)
    (hA : (derivationMatrix y δ).det ≠ 0) {N : Subfield M} (hN : N = ⊤) (hBN : ∀ b ∈ B, b ∈ N) (hyN : ∀ s, y s ∈ N)
    {e : M → P} (he : IsDerivationOn φ N e) (heB : ∀ b ∈ B, e b = 0) {f : M} (hf : f ∈ N) :
    e f = ∑ b, gradientCoords y δ f b * e (y b) := by
  obtain ⟨w, hw⟩ := exists_eq_sum_mul_of_isDerivationOn hsep hδ hδB hA hN hBN hyN he heB
  rw [hw f hf]
  simp only [apply_eq_sum_gradientCoords_mul hA f, Finset.mul_sum, hw _ (hyN _)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution
