import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IdealPowers
import Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowersDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.WeaklyRegularTuple
noncomputable section

section

universe u

variable {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IsWeaklyRegularTuple {c : ℕ} (f : Fin c → S) : Prop :=
  ∀ k : Fin c, ∀ a : S, a * f k ∈ Ideal.span (f '' {s | s < k}) → a ∈ Ideal.span (f '' {s | s < k})

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IsWeaklyRegularTuple.init {c : ℕ} {f : Fin (c + 1) → S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IsWeaklyRegularTuple f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IsWeaklyRegularTuple (fun s : Fin c => f s.castSucc) := by
  intro k a ha
  have hset : (fun s : Fin c => f s.castSucc) '' {s | s < k} = f '' {s | s < k.castSucc} := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      have hs' : (s : ℕ) < c := lt_of_lt_of_le (Fin.lt_def.mp hs) (Nat.le_of_lt_succ (by simp))
      refine ⟨s.castLT hs', ?_, by simp⟩
      exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hs)
  rw [hset] at ha ⊢
  exact h k.castSucc a ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.image_lt_last_eq_range_castSucc {c : ℕ} (f : Fin (c + 1) → S) :
    f '' {s | s < Fin.last c} = Set.range (fun s : Fin c => f s.castSucc) := by
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.castLT (Fin.lt_def.mp hs), by simp⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s.castSucc, Fin.castSucc_lt_last s, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.isWeaklyRegularTuple_of_isWeaklyRegular_ofFn {c : ℕ} (f : Fin c → S)
    (h : RingTheory.Sequence.IsWeaklyRegular S (List.ofFn f)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.IsWeaklyRegularTuple f := by
  intro k a ha
  have hk : (k : ℕ) < (List.ofFn f).length := by simp
  have hr := ((RingTheory.Sequence.isWeaklyRegular_iff_Fin S _).mp h) ⟨k, hk⟩
  have hset : {r | r ∈ (List.ofFn f).take (k : ℕ)} = f '' {s | s < k} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_take_iff_getElem, List.getElem_ofFn,
      List.length_ofFn]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, Fin.lt_def.mpr (by simp; omega), rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, by have := Fin.lt_def.mp hs; omega, rfl⟩
  have hJ : (Ideal.ofList ((List.ofFn f).take (k : ℕ)) • ⊤ : Submodule S S) =
      Ideal.span (f '' {s | s < k}) := by
    rw [Ideal.ofList, hset, Ideal.smul_eq_mul, Ideal.mul_top]
  have hfk : (List.ofFn f)[(⟨(k : ℕ), hk⟩ : Fin (List.ofFn f).length)] = f k := by
    simp [Fin.getElem_fin]
  rw [hJ, hfk] at hr
  have h0 : (f k) • (Submodule.Quotient.mk a : S ⧸ Ideal.span (f '' {s | s < k})) =
      (f k) • (0 : S ⧸ Ideal.span (f '' {s | s < k})) := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      mul_comm]
    exact ha
  have := hr h0
  exact (Submodule.Quotient.mk_eq_zero _).mp this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence.IdealPowers.WeaklyRegularTuple
