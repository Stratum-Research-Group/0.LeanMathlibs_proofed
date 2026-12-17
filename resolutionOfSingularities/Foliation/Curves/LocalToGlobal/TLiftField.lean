import Foliation.Curves.LocalToGlobal.ChartCoordinatesLift

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

noncomputable def tLift (S : StrictHenselianSetting k Ω E) : Fin S.frame.residueTrdeg → E := fun j => S.residueEvalInv (S.frame.residueCoord j)

noncomputable def tLiftField (S : StrictHenselianSetting k Ω E) : IntermediateField k E := IntermediateField.adjoin k (Set.range (tLift S))

theorem t_mem_Ka (hS : S.IsStandard) (j : Fin S.frame.residueTrdeg) : S.frame.residueCoord j ∈ algClosureInCompletion S.residueField :=
  Foliation.Curves.LocalToGlobal.mem_algClosureInCompletion_of_mem_residueField ((isMonomialFrame_Fr hS).residueCoord_mem j)

noncomputable def tInKa (hS : S.IsStandard) : Fin S.frame.residueTrdeg → algClosureInCompletion S.residueField := fun j => ⟨S.frame.residueCoord j, t_mem_Ka hS j⟩

theorem aeval_tInKa (hS : S.IsStandard) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    ((MvPolynomial.aeval (tInKa hS) P : algClosureInCompletion S.residueField) : Ω) = MvPolynomial.aeval S.frame.residueCoord P := by
  have := MvPolynomial.comp_aeval_apply (f := tInKa hS) (algClosureInCompletion S.residueField).val P
  exact this

theorem aeval_t_mem_Ka (hS : S.IsStandard) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    MvPolynomial.aeval S.frame.residueCoord P ∈ algClosureInCompletion S.residueField := by
  rw [← aeval_tInKa hS P]; exact (MvPolynomial.aeval (tInKa hS) P).2

theorem up_aeval_t_eq_aeval_tLift (hS : S.IsStandard) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord P) = MvPolynomial.aeval (tLift S) P := by
  rw [← aeval_tInKa hS P]
  have h1 : S.residueEvalInv ((MvPolynomial.aeval (tInKa hS) P : algClosureInCompletion S.residueField) : Ω) =
      ((upAlgHom hS (MvPolynomial.aeval (tInKa hS) P) : FTaField hS) : E) := rfl
  rw [h1]
  have h2 := MvPolynomial.comp_aeval_apply (f := tInKa hS) (upAlgHom hS) P
  have h3 := MvPolynomial.comp_aeval_apply (f := fun i => upAlgHom hS (tInKa hS i)) (FTaField hS).val P
  change (FTaField hS).val (upAlgHom hS (MvPolynomial.aeval (tInKa hS) P)) = _
  rw [h2, h3]
  rfl

theorem tLift_mem_FTaField (hS : S.IsStandard) (j : Fin S.frame.residueTrdeg) : tLift S j ∈ FTaField hS := up_mem_FTaField hS (t_mem_Ka hS j)

theorem tLiftField_le_FTaField (hS : S.IsStandard) : tLiftField S ≤ FTaField hS :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact tLift_mem_FTaField hS j)

theorem ev_aeval_tLift (hS : S.IsStandard) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    S.residueEval (MvPolynomial.aeval (tLift S) P) = MvPolynomial.aeval S.frame.residueCoord P := by
  rw [← up_aeval_t_eq_aeval_tLift hS P, ev_up_of_mem_Ka hS (aeval_t_mem_Ka hS P)]

theorem aeval_tLift_mem_FTaField (hS : S.IsStandard) (P : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    MvPolynomial.aeval (tLift S) P ∈ FTaField hS := by
  rw [← up_aeval_t_eq_aeval_tLift hS P]; exact up_mem_FTaField hS (aeval_t_mem_Ka hS P)

theorem norm_ev_eq_one_of_mem_tLiftField (hS : S.IsStandard) {a : E} (ha : a ∈ tLiftField S) (h0 : a ≠ 0) : ‖S.residueEval a‖ = 1 := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  have hQ : Q ≠ 0 := by rintro rfl; apply h0; simp
  have hP : P ≠ 0 := by rintro rfl; apply h0; simp
  have hQ1 := (isMonomialFrame_Fr hS).residueCoord_algIndep Q hQ
  have hP1 := (isMonomialFrame_Fr hS).residueCoord_algIndep P hP
  have hevQ : S.residueEval (MvPolynomial.aeval (tLift S) Q) ≠ 0 := by
    rw [ev_aeval_tLift hS]; intro h; rw [h, norm_zero] at hQ1; exact zero_ne_one hQ1
  change ‖S.residueEval ((MvPolynomial.aeval (tLift S) P) / (MvPolynomial.aeval (tLift S) Q))‖ = 1
  rw [ev_div hS (aeval_tLift_mem_FTaField hS P).1 (aeval_tLift_mem_FTaField hS Q).1 hevQ, norm_div, ev_aeval_tLift hS, ev_aeval_tLift hS, hP1,
    hQ1, div_one]

theorem up_div_of_isStandard (hS : S.IsStandard) {a b : Ω} (ha : a ∈ algClosureInCompletion S.residueField) (hb : b ∈ algClosureInCompletion S.residueField) (hb0 : b ≠ 0) :
    S.residueEvalInv (a / b) = S.residueEvalInv a / S.residueEvalInv b := by
  have hub : S.residueEval (S.residueEvalInv b) ≠ 0 := by rw [ev_up_of_mem_Ka hS hb]; exact hb0
  refine up_eq_of_ev_eq hS ((algClosureInCompletion S.residueField).div_mem ha hb) ((FTaField hS).div_mem (up_mem_FTaField hS ha) (up_mem_FTaField hS hb)) ?_
  rw [ev_div hS (up_mem_FTaField hS ha).1 (up_mem_FTaField hS hb).1 hub, ev_up_of_mem_Ka hS ha, ev_up_of_mem_Ka hS hb]

theorem up_mem_tLiftField (hS : S.IsStandard) {z : Ω} (hz : z ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord)) : S.residueEvalInv z ∈ tLiftField S := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : MvPolynomial.aeval S.frame.residueCoord Q = 0
  · change S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord P / MvPolynomial.aeval S.frame.residueCoord Q) ∈ tLiftField S
    rw [hQ, div_zero, show S.residueEvalInv 0 = 0 by simpa using up_algebraMap_of_isStandard hS (0 : k)]
    exact (tLiftField S).zero_mem
  change S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord P / MvPolynomial.aeval S.frame.residueCoord Q) ∈ tLiftField S
  rw [up_div_of_isStandard hS (aeval_t_mem_Ka hS P) (aeval_t_mem_Ka hS Q) hQ, up_aeval_t_eq_aeval_tLift hS, up_aeval_t_eq_aeval_tLift hS]
  refine (tLiftField S).div_mem ?_ ?_
  · exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  · exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩)

theorem exists_up_eq_of_mem_tLiftField (hS : S.IsStandard) {x : E} (hx : x ∈ tLiftField S) :
    ∃ z ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord), S.residueEvalInv z = x := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  have hmem : ∀ R : MvPolynomial (Fin S.frame.residueTrdeg) k,
      MvPolynomial.aeval S.frame.residueCoord R ∈ IntermediateField.adjoin k (Set.range S.frame.residueCoord) := fun R =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨R, rfl⟩)
  by_cases hQ : MvPolynomial.aeval S.frame.residueCoord Q = 0
  · refine ⟨0, (IntermediateField.adjoin k _).zero_mem, ?_⟩
    have hQ' : MvPolynomial.aeval (tLift S) Q = 0 := by rw [← up_aeval_t_eq_aeval_tLift hS, hQ]; simpa using up_algebraMap_of_isStandard hS (0 : k)
    change S.residueEvalInv 0 = MvPolynomial.aeval (tLift S) P / MvPolynomial.aeval (tLift S) Q
    rw [hQ', div_zero]; simpa using up_algebraMap_of_isStandard hS (0 : k)
  refine ⟨MvPolynomial.aeval S.frame.residueCoord P / MvPolynomial.aeval S.frame.residueCoord Q, div_mem (hmem P) (hmem Q), ?_⟩
  rw [up_div_of_isStandard hS (aeval_t_mem_Ka hS P) (aeval_t_mem_Ka hS Q) hQ, up_aeval_t_eq_aeval_tLift hS, up_aeval_t_eq_aeval_tLift hS]
  rfl

end Foliation.Curves.LocalToGlobal
