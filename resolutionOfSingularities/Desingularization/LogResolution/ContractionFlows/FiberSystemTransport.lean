import Desingularization.LogResolution.ContractionFlows.PthPowerSubalgebra
import Desingularization.LogResolution.ContractionFlows.RadicialSubstitution
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems IntermediateField

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData

section
variable {k L L' : Type u} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']

theorem isRelativePBasis_map {σ : Type} [Fintype σ] [DecidableEq σ] {B : IntermediateField k L} {y : σ → L} (e : L ≃ₐ[k] L')
    (hy : IsRelativePBasis B y) : IsRelativePBasis (B.map (e : L →ₐ[k] L')) (fun i => e (y i)) := by
  obtain ⟨l, tb, hBt, hpb⟩ := hy
  refine ⟨l, fun i => e (tb i), ?_, ?_⟩
  · rw [hBt, IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  · have h := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_ringEquiv (e : L ≃+* L') hpb
    have h2 : (fun i => (e : L ≃+* L') (Sum.elim tb y i)) =
        Sum.elim (fun i => e (tb i)) (fun i => e (y i)) := by
      funext i; cases i <;> rfl
    rw [h2] at h
    exact h

theorem isFiberSystem_map {P : Type u} [NormedField P] [Algebra k P] {m : ℕ} {B : IntermediateField k L}
    {y : Fin m → L} (e : L ≃ₐ[k] L') {η' : L' →ₐ[k] P} {Ψ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (h : IsFiberSystem B y (η'.comp (e : L →ₐ[k] L')) Ψ) :
    IsFiberSystem (B.map (e : L →ₐ[k] L')) (fun i => e (y i)) η' (Ψ.comp (e.symm : L' →ₐ[k] L)) := by
  obtain ⟨⟨hc, hcon, hcst⟩, het, huniv⟩ := h
  refine ⟨⟨fun h' => ?_, fun h' I => ?_, fun b hb => ?_⟩, ?_, ?_⟩
  · simpa using hc (e.symm h')
  · simpa using hcon (e.symm h') I
  · obtain ⟨b₀, hb₀, rfl⟩ := hb
    simpa using hcst b₀ hb₀
  · simpa using het
  · intro Q _ _ _ i hi σ' _ Ψ' hΨ'
    have hctr : IsContractingPolydisc B (i.comp (η'.comp (e : L →ₐ[k] L'))) (Ψ'.comp (e : L →ₐ[k] L')) := by
      obtain ⟨c1, c2, c3⟩ := hΨ'
      exact ⟨fun h => by simpa using c1 (e h), fun h I => by simpa using c2 (e h) I,
        fun b hb => by simpa using c3 (e b) ⟨b, hb, rfl⟩⟩
    obtain ⟨τ, hτ, hτΨ⟩ := huniv Q i hi σ' (Ψ'.comp (e : L →ₐ[k] L')) hctr
    refine ⟨τ, hτ, fun h' => ?_⟩
    simpa using hτΨ (e.symm h')
end

section
variable {k N M' : Type u} [Field k] [Field N] [Field M'] [Algebra k N] [Algebra k M'] {p : ℕ}
  [hp : Fact p.Prime] [CharP M' p]

theorem exists_derivation_ne_zero_of_not_mem_fieldRange [PerfectField k] (j : N →ₐ[k] M') (BN : IntermediateField k N) {m : ℕ} {y' : Fin m → M'}
    (hy' : IsRelativePBasis (BN.map j) y') {z : M'} {f : N} (hz : z ^ p = j f) (hzn : z ∉ j.fieldRange) :
    ∃ D : Derivation k N N, (∀ b ∈ BN, D b = 0) ∧ D f ≠ 0 := by
  haveI : CharP N p := (j : N →+* M').charP j.toRingHom.injective p
  by_cases hf : f ∈ baseMulPthPowers p BN
  · exfalso
    apply hzn
    obtain ⟨r, b, x, hfx⟩ := exists_sum_of_mem_baseMulPthPowers p BN hf
    refine mem_of_pow_eq_sum_mul_pow hy' j.fieldRange ?_
      (fun i => (⟨j (b i), b i, (b i).2, rfl⟩ : BN.map j)) (fun i => j (x i))
      (fun i => AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩) ?_
    · rintro _ ⟨b, _, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨b, rfl⟩
    · rw [hz, hfx, map_sum]
      simp [map_mul, map_pow]
  · obtain ⟨D, hD, hDf⟩ := exists_derivation_eq_zero_apply_eq_one (baseMulPthPowers p BN) (pow_mem_baseMulPthPowers p BN) hf
    exact ⟨D, fun b hb => hD b (le_baseMulPthPowers p BN hb), by rw [hDf]; exact one_ne_zero⟩
end
end Desingularization.LogResolution.ArtinSchreierFlows.RelativeFiberData
