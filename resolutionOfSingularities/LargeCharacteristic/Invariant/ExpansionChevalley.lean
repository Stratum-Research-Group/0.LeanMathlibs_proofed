import LargeCharacteristic.LimitLemma.Setting
import LargeCharacteristic.Foundations.CompleteLocal
import LargeCharacteristic.PowerSeriesComplete

noncomputable section

namespace LargeCharacteristic

namespace ExpansionChevalley

open IsLocalRing

universe u

theorem exists_comap_sup_pow_le {q n : ℕ} (T : LimitLemma.Setting.{u} q n) (I : Ideal T.BB) :
    ∃ M : ℕ, Ideal.comap T.io (I ⊔ maximalIdeal T.BB ^ M) ≤
      Ideal.comap T.io I ⊔ maximalIdeal T.Lam ^ 2 := by
  have hA : Antitone fun M : ℕ => Ideal.comap T.io (I ⊔ maximalIdeal T.BB ^ M) :=
    fun a b hab => Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right hab) _)
  obtain ⟨M, hM⟩ := chevalley_exists_le (D := T.Lam)
    (fun M : ℕ => Ideal.comap T.io (I ⊔ maximalIdeal T.BB ^ M)) hA 2
  refine ⟨M, hM.trans (le_of_eq ?_)⟩
  rw [← Ideal.comap_iInf, krull_iInf_sup_pow]

end ExpansionChevalley

end LargeCharacteristic

end
