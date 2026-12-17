import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MatchedLogCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra

def sumReassocEquiv (R N I : Type*) (e e' : ℕ) :
    (R ⊕ ((N ⊕ Fin e) ⊕ I)) ⊕ Fin e' ≃ R ⊕ N ⊕ I ⊕ Fin (e + e') where
  toFun
    | .inl (.inl i) => .inl i
    | .inl (.inr (.inl (.inl n))) => .inr (.inl n)
    | .inl (.inr (.inl (.inr k))) => .inr (.inr (.inr (finSumFinEquiv (.inl k))))
    | .inl (.inr (.inr i)) => .inr (.inr (.inl i))
    | .inr k => .inr (.inr (.inr (finSumFinEquiv (.inr k))))
  invFun
    | .inl i => .inl (.inl i)
    | .inr (.inl n) => .inl (.inr (.inl (.inl n)))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr k)) => Sum.elim (fun k₁ => .inl (.inr (.inl (.inr k₁)))) (fun k₂ => .inr k₂)
        (finSumFinEquiv.symm k)
  left_inv := by
    rintro ((i | ((n | k) | i)) | k) <;> simp
  right_inv := by
    rintro (i | n | i | k)
    · rfl
    · rfl
    · rfl
    · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective k
      rcases y with k | k <;> simp

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ProductBaseSubalgebra
