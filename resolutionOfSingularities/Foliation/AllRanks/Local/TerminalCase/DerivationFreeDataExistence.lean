import Foliation.AllRanks.Local.TerminalCase.TerminalDataFromBridgeInputs
import Foliation.Curves.Local.BoundedCase.InputStatementProofs

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations

theorem derivationFreeDataExist : DerivationFreeDataExist.{u} := by
  intro k Ω _ _ _ _ K F h
  obtain ⟨e2a, e2b, e2c, e2cN, e2d, e2e, e2f, e4, e7, d1, l1, l2, l3, l4p, l4, l5, l6, l7, d5, d7, l8, d8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, hB, hBr, e23, e28, nuapi⟩ := allStatements_of_std K F h
  obtain ⟨T, hT, -, -, hnew⟩ := l15.1
    ⟨0, fun j => j.elim0, fun j => j.elim0⟩ (fun j => j.elim0) (fun p => p.1.elim0)
  have hTK : ∀ p, T.elemAt p ∈ K := by
    rintro ⟨b, t⟩
    exact (hnew b (Nat.zero_le _)).2 t
  obtain ⟨n, z, hzK, -, hzi, hzs⟩ := Curves.Local.BoundedCase.integralTranscendenceBasisExists K F h T hT hTK
  obtain ⟨c, hc⟩ := Curves.Local.BoundedCase.maxThickChartExists K F h T hT
  exact ⟨T, n, z, c, ⟨h, hT, hTK, hzK, hzi, hzs, hc⟩⟩

end Foliation.AllRanks.Local.TerminalCase
