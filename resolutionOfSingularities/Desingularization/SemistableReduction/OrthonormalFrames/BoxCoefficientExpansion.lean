import Desingularization.SemistableReduction.OrthonormalFrames.BoxCoefficients
universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} {η : K →ₐ[k] P}
  {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

lemma boxCoeff_tangent_mul_pow (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) (h b : K) :
    (boxCoeff (Φ (h * b ^ p ^ D)) : (Fin n → Fin (p ^ D)) → P) = η b ^ p ^ D • boxCoeff (Φ h) := by
  funext I
  simp only [boxCoeff, map_mul, map_pow, Pi.smul_apply, smul_eq_mul]
  rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.coeff_mul_pow_char_pow_of_lt D _ _ _ (boxExponent_mem_box I), vc.const, mul_comm]

theorem exists_eq_sum_mul_pow_of_linearIndependent_boxCoeff [CharP K p] (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) {y : Fin n → K} (hy : ∀ a : K, MemPowSpanMonomials (p ^ D) y a)
    (g : (Fin n → Fin (p ^ D)) → K)
    (hind : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∑ J, Y J • (boxCoeff (Φ (g J)) : (Fin n → Fin (p ^ D)) → P) = 0 → Y = 0) :
    ∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D := by
  classical
  have : ExpChar K p := ExpChar.prime hp.out
  set e : (Fin n → Fin (p ^ D)) → K := fun I => ∏ m, y m ^ (I m : ℕ) with he
  choose b hb using fun J => hy (g J)
  set Fk : K →+* K := iterateFrobenius K p D
  have hFk : ∀ x, Fk x = x ^ p ^ D := fun x => by simp [Fk, iterateFrobenius_def]
  set F : K →+* P := (η : K →+* P).comp Fk
  have hvg : ∀ J, (boxCoeff (Φ (g J)) : (Fin n → Fin (p ^ D)) → P) = ∑ I, F (b J I) • boxCoeff (Φ (e I)) := fun J => by
    conv_lhs => rw [hb J]
    rw [map_sum, boxCoeff_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [boxCoeff_tangent_mul_pow vc D, show F (b J I) = η (b J I) ^ p ^ D by simp [F, hFk]]
  set Gm : Matrix (Fin n → Fin (p ^ D)) (Fin n → Fin (p ^ D)) P := Matrix.of fun J => boxCoeff (Φ (g J))
  set Em : Matrix (Fin n → Fin (p ^ D)) (Fin n → Fin (p ^ D)) P := Matrix.of fun I => boxCoeff (Φ (e I))
  have hG : Gm = (Matrix.of b).map F * Em := by
    ext J K'
    simp only [Gm, Em, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, hvg J, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hGu : IsUnit Gm := by
    rw [← Matrix.linearIndependent_rows_iff_isUnit, Fintype.linearIndependent_iff]
    intro Y hY
    have := hind Y hY
    exact fun J => congrFun this J
  have hdet : F (Matrix.of b).det ≠ 0 := by
    have hu := (Matrix.isUnit_iff_isUnit_det Gm).1 hGu
    rw [hG, Matrix.det_mul, IsUnit.mul_iff] at hu
    rw [RingHom.map_det]; exact hu.1.ne_zero
  have hbu : IsUnit (Matrix.of b).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hdet ?_
    rw [h0, map_zero]
  set bi := (Matrix.of b)⁻¹
  have hinv : bi.map Fk * (Matrix.of b).map Fk = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hbu, Matrix.map_one _ (map_zero Fk) (map_one Fk)]
  have hgv : g = ((Matrix.of b).map Fk).mulVec e := by
    funext J
    rw [hb J]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, hFk, he]
    exact Finset.sum_congr rfl fun I _ => mul_comm _ _
  have hev : e = (bi.map Fk).mulVec g := by
    rw [hgv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  intro a
  obtain ⟨c, hc⟩ := hy a
  refine ⟨fun J => ∑ I, bi I J * c I, ?_⟩
  rw [hc]
  have : ∀ I, ∏ m, y m ^ (I m : ℕ) = e I := fun I => rfl
  simp only [this]
  rw [hev]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hFk, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [sum_pow_char_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_pow]; ring
end

end Desingularization.SemistableReduction.AffinoidFrames.IndependentSpans
