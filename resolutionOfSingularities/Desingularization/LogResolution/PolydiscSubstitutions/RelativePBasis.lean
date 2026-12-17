import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems IntermediateField

variable {k M : Type u} [Field k] [Field M] [Algebra k M]

theorem isRelativePBasis_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (B : IntermediateField k M) {z : ι → M} (e : ι' ≃ ι) (h : IsRelativePBasis B z) : IsRelativePBasis B (z ∘ ⇑e) := by
  obtain ⟨l, tb, hB, hpb⟩ := h
  refine ⟨l, tb, hB, ?_⟩
  have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv (Equiv.sumCongr (Equiv.refl (Fin l)) e) hpb
  convert this using 1
  funext x
  rcases x with a | a <;> rfl

theorem isPBasis_of_ringExpChar_eq_one {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → M) (h1 : ringExpChar M = 1) :
    IsPBasis z := by
  unfold IsPBasis
  rw [h1]
  intro f
  refine ⟨fun _ => f, ?_, ?_⟩
  · beta_reduce
    rw [Fintype.sum_unique]
    simp
  · intro a ha
    funext I
    rw [ha, Fintype.sum_unique]
    have hI : I = default := Subsingleton.elim _ _
    subst hI
    simp

theorem isPBasis_of_isRelativePBasis_bot [PerfectField k] {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → M}
    (h : IsRelativePBasis (⊥ : IntermediateField k M) z) : IsPBasis z := by
  obtain ⟨l, tb, hB, hpb⟩ := h
  by_cases hl : l = 0
  · subst hl
    have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringExpChar_comp_equiv (Equiv.emptySum (Fin 0) σ).symm hpb
    convert this using 1
    funext i
    rfl
  · obtain ⟨q, hq⟩ := ExpChar.exists k
    have := hq
    have : ExpChar M q := expChar_of_injective_algebraMap (algebraMap k M).injective q
    have hexp : ringExpChar M = q := ringExpChar.eq M q
    rcases hq with _ | ⟨hprime⟩
    · exact isPBasis_of_ringExpChar_eq_one z hexp
    · exfalso
      have hp1 : 1 < q := hprime.one_lt
      unfold IsPBasis at hpb
      rw [hexp] at hpb
      set i0 : Fin l := ⟨0, Nat.pos_of_ne_zero hl⟩
      have hmem : tb i0 ∈ (⊥ : IntermediateField k M) := by
        rw [hB]
        exact subset_adjoin _ _ ⟨i0, rfl⟩
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
      obtain ⟨d, hd⟩ := surjective_frobenius k q c
      have hpow : tb i0 = (algebraMap k M d) ^ q := by
        rw [← hc, ← hd, frobenius_def, map_pow]
      let one : Fin q := ⟨1, hp1⟩
      let zero : Fin q := ⟨0, by omega⟩
      let I0 : (Fin l ⊕ σ) → Fin q := fun i => if i = Sum.inl i0 then one else zero
      let Z : (Fin l ⊕ σ) → Fin q := fun _ => zero
      have hI0 : I0 ≠ Z := by
        intro h
        have := congrArg Fin.val (congrFun h (Sum.inl i0))
        simp [I0, Z, one, zero] at this
      have hmonI0 : (∏ i, Sum.elim tb z i ^ ((I0 i : Fin q) : ℕ)) = tb i0 := by
        rw [Fintype.prod_eq_single (Sum.inl i0)]
        · simp [I0, one]
        · intro i hi
          simp [I0, hi, zero]
      have hmonZ : (∏ i, Sum.elim tb z i ^ ((Z i : Fin q) : ℕ)) = 1 := by simp [Z, zero]
      have hq0 : q ≠ 0 := by omega
      obtain ⟨a, -, hu⟩ := hpb (tb i0)
      have h1 := hu (fun I => if I = I0 then 1 else 0) (by
        beta_reduce
        rw [Finset.sum_eq_single I0]
        · simp [hmonI0]
        · intro b _ hb
          simp [hb, zero_pow hq0]
        · simp)
      have h2 := hu (fun I => if I = Z then algebraMap k M d else 0) (by
        beta_reduce
        rw [Finset.sum_eq_single Z]
        · simp [hmonZ, hpow]
        · intro b _ hb
          simp [hb, zero_pow hq0]
        · simp)
      have := congrFun (h1.trans h2.symm) I0
      simp [hI0] at this

end Desingularization.LogResolution.ArtinSchreierFlows.RelativePBasisEquiv
