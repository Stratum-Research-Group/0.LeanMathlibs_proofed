import Foliation.Curves.Local.NormalModule.GaloisInvariantConnectionMatrix
import Foliation.CodimOne.CurvesInputs.DerivationComplementStatement
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Curves.Local.Derivations.BoundedDerivationExtension
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions
import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField
import Foliation.AllRanks.Local.Statement.ConnectionMatrices

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.NormalModule Local.Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem restrictToRelative_sum_smul (S : DenseBlockData F) {ι : Type} [Fintype ι] (c : ι → Ω) (w : ι → DerivationDual k (algClosureInCompletion K) Ω) :
    S.restrictToRelative (∑ i, c i • w i) = ∑ i, c i • S.restrictToRelative (w i) := by
  ext θ
  simp [DenseBlockData.restrictToRelative, LinearMap.sum_apply]

theorem lieDeriv_sum_smul {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh) {ι : Type}
    [Fintype ι] (c : ι → Ω) (w : ι → DerivationDual k (algClosureInCompletion K) Ω) :
    lieDeriv hext (∑ i, c i • w i) = ∑ i, (Dh (c i) • w i + c i • lieDeriv hext (w i)) := by
  have : lieDeriv hext (∑ i, c i • w i) = lieDerivHom hext (∑ i, c i • w i) := rfl
  rw [this, map_sum]
  exact Finset.sum_congr rfl fun i _ => lieDeriv_smul hext (c i) (w i)

theorem liftToNormal_mem_and_restrict_eq (S : DenseBlockData F) (hbij : Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω)))
    (lam : Module.Dual Ω S.relativeDerivations) : S.liftToNormal lam ∈ normalSubmodule K ∧ S.restrictToRelative (S.liftToNormal lam) = lam := by
  obtain ⟨ω, hω⟩ := hbij.2 lam
  have h : ∃ ω ∈ normalSubmodule K, S.restrictToRelative ω = lam := ⟨ω, ω.2, hω⟩
  unfold DenseBlockData.liftToNormal
  rw [dif_pos h]
  exact h.choose_spec

theorem mem_relAlgClosure_iff_isAlgebraic (L : IntermediateField k Ω) (x : Ω) : x ∈ relAlgClosure L ↔ IsAlgebraic L x := by
  rw [relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem mem_relAlgClosure_of_mem (L : IntermediateField k Ω) {x : Ω} (hx : x ∈ L) : x ∈ relAlgClosure L := by
  rw [mem_relAlgClosure_iff_isAlgebraic]
  exact isAlgebraic_algebraMap (⟨x, hx⟩ : L)

theorem charZero_of_charZero_base [CharZero k] : CharZero Ω :=
  charZero_of_injective_algebraMap (algebraMap k Ω).injective

theorem lieDerivative_matrix_mem_completionIn (hstd : IsStandardFramedSetup K F) (T : BlockTower Ω) (c2 : ℕ) (z : Fin c2 → Ω) (Rf : TowerChart F T)
    (hS : Statement.IsStandardDenseData (⟨0, T, c2, z, Rf⟩ : DenseBlockData F))
    (om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω) (hom : ∀ a, om a ∈ normalSubmodule K) (hli : LinearIndependent Ω om)
    (P : Matrix (Fin c2) (Fin c2) Ω) (hPu : IsUnit P.det)
    (hP : ∀ l, ∑ m, P l m • om m = (⟨0, T, c2, z, Rf⟩ : DenseBlockData F).liftToNormal ((⟨0, T, c2, z, Rf⟩ : DenseBlockData F).relativeDifferentialDense l))
    (δ : Derivation k Ω Ω) (hδ : δ ∈ boundedDerivations k Ω) (hδK : ∀ a ∈ K, δ a ∈ K)
    (Dj : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hext : ExtendsDerivation Dj δ) (B : Matrix (Fin c2) (Fin c2) Ω)
    (hB : ∀ a, lieDeriv hext (om a) = ∑ b, B a b • om b) :
    ∀ l l', gaugeTransform δ B P l l' ∈ completionIn K := by
  classical
  have hcz : CharZero k := hstd.1.1
  have hcΩ : CharZero Ω := charZero_of_charZero_base (k := k)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hC2, -, -, -, -, -, -, -, -, -, -, -, hC10, -, -, -, -, hC15, -, -, -,
    -, -, -, -, hBas, -, -, -, -⟩ := allStatements_of_std K F hstd
  set S0 : DenseBlockData F := ⟨0, T, c2, z, Rf⟩ with hS0

  obtain ⟨⟨hinj, -⟩, -, -, -, -, hbij⟩ := CodimOne.CurvesInputs.derivationComplement_partialDerivatives_of_dFree S0 hS
  have hdense : Dense ((algClosureInCompletion K : IntermediateField k Ω) : Set Ω) := hstd.1.2.2.dense_relAlgClosure
  have hbdd : IsBoundedDerivation δ := (mem_boundedDerivations_iff δ).1 hδ
  have hext' : ∀ h : algClosureInCompletion K, δ (h : Ω) = ((Dj h : algClosureInCompletion K) : Ω) := fun h => hext h
  by_cases hne : ∃ a : algClosureInCompletion K, (a : Ω) ∈ K ∧ Dj a ≠ 0
  swap
  ·
    push Not at hne
    have hkillK : ∀ a ∈ K, δ a = 0 := by
      intro a ha
      have haK : a ∈ algClosureInCompletion K := mem_relAlgClosure_of_mem K ha
      have := hext' ⟨a, haK⟩
      rw [hne ⟨a, haK⟩ ha] at this
      simpa using this
    have hkillKa : ∀ a : algClosureInCompletion K, δ a = 0 := fun a =>
      Curves.Local.ThickTowers.derivation_eq_zero_of_isAlgebraic_over_killed_subfield δ K hkillK ((mem_relAlgClosure_iff_isAlgebraic K a).1 a.2)
    have h0 : IsBoundedDerivation (0 : Derivation k Ω Ω) := (mem_boundedDerivations_iff 0).1 (Submodule.zero_mem _)
    have hδ0 : δ = 0 := boundedDerivation_eq_of_eqOn_dense (algClosureInCompletion K) hdense hbdd h0 (fun a => by rw [hkillKa a, Derivation.zero_apply])
    have hDj0 : ∀ h : algClosureInCompletion K, Dj h = 0 := fun h => by
      have := hext' h
      rw [hδ0] at this
      exact Subtype.ext (by simpa using this.symm)
    have hLD : ∀ ω, lieDeriv hext ω = 0 := by
      intro ω
      ext θ
      have hbr : derivationBracket hext θ = 0 := by
        ext h
        rw [derivationBracket_apply, hDj0 h, _root_.map_zero, hδ0]
        simp
      rw [lieDeriv_apply, hbr, hδ0]
      simp
    have hB0 : ∀ a b, B a b = 0 := by
      intro a b
      have h1 := hB a
      rw [hLD] at h1
      exact Fintype.linearIndependent_iff.1 hli (B a) h1.symm b
    intro l l'
    have hg : gaugeTransform δ B P = 0 := by
      have hBz : B = 0 := Matrix.ext hB0
      rw [hBz, hδ0]
      have h00 : entrywiseDeriv (0 : Derivation k Ω Ω) P = 0 := by ext i j; simp [entrywiseDeriv]
      rw [gaugeTransform, h00]
      simp
    rw [hg, Matrix.zero_apply]
    exact subset_closure K.zero_mem
  · obtain ⟨a0, ha0K, ha0⟩ := hne
    set S : DenseBlockData F := ⟨Dj, T, c2, z, Rf⟩ with hSdef
    have hstdS : S.IsStandard :=
      { standard := hS.std
        derivation_mem_field := fun a ha => by
          show ((Dj a : algClosureInCompletion K) : Ω) ∈ K
          rw [← hext' a]; exact hδK _ ha
        exists_derivation_ne_zero := ⟨a0, ha0K, ha0⟩
        tower_maxThick := hS.maxThick
        tower_mem_field := hS.tower_mem
        denseBlock_mem_field := hS.z_mem
        denseBlock_algebraicIndependent := hS.z_indep
        isAlgebraic_adjoin_denseBlock := hS.z_span
        flatChart_isChart := hS.Rf_isChart }
    have hDB : S.IsDerivationBounded := by
      unfold DenseBlockData.IsDerivationBounded
      have hle := Foliation.Curves.Local.ThickTowers.derivationOrder_le_derivationOrderOn δ (algClosureInCompletion K)
      have heq : (fun a : algClosureInCompletion K => ((S.derivation a : algClosureInCompletion K) : Ω)) = fun a : algClosureInCompletion K => δ (a : Ω) := funext fun a => (hext' a).symm
      rw [heq]
      exact lt_of_lt_of_le hbdd hle
    have hLJ : S.towerTopField ≤ algClosureInCompletion K := S.towerTopField_le_Ka hstdS
    have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = S.derivationFn a := by
      refine ⟨δ, hδ, fun a => ?_⟩
      show δ a = derivationToFun Dj a
      unfold derivationToFun
      rw [dif_pos (hLJ a.2)]
      exact hext' ⟨a, hLJ a.2⟩
    obtain ⟨hext2, -, -⟩ := S.extendedDerivation_extends_and_preserves_completionIn_and_comm_decompositionGroup hC15 hBas hstdS hDB
    have hDhat : S.extendedDerivation = δ := by
      have hmem : S.extendedDerivation ∈ boundedDerivations k Ω := by
        unfold DenseBlockData.extendedDerivation
        rw [dif_pos hex]
        exact hex.choose_spec.1
      refine boundedDerivation_eq_of_eqOn_dense (algClosureInCompletion K) hdense ((mem_boundedDerivations_iff _).1 hmem) hbdd (fun a => ?_)
      have h1 := hext2 a
      simp only [IntermediateField.algebraMap_apply] at h1
      rw [h1, hext' a]
    have hbr : ∀ θ, derivationBracket hext2 θ = derivationBracket hext θ := by
      intro θ
      ext h
      rw [derivationBracket_apply, derivationBracket_apply, hDhat]
    have hLDeq : ∀ ω, lieDeriv hext2 ω = lieDeriv hext ω := by
      intro ω
      ext θ
      rw [lieDeriv_apply, lieDeriv_apply, hbr, hDhat]
    set e : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω := fun l => S0.liftToNormal (S0.relativeDifferentialDense l) with he_def
    have he : ∀ l, e l ∈ normalSubmodule K ∧ S0.restrictToRelative (e l) = S0.relativeDifferentialDense l := fun l => liftToNormal_mem_and_restrict_eq S0 hbij (S0.relativeDifferentialDense l)
    set Bm : Matrix (Fin c2) (Fin c2) Ω := fun l q => S.connectionEntry l q with hBm
    have h10 := S.normalConnection_relativeDifferentialDense_eq_sum_B hC15 hBas hC10 hstdS hDB hext2
    have hkey : ∀ l, S0.restrictToRelative (lieDeriv hext (e l)) = ∑ q, Bm l q • S0.relativeDifferentialDense q := by
      intro l
      rw [← hLDeq]
      exact h10 l
    have hspan : ∀ c : Fin c2 → Ω, ∑ m, c m • om m ∈ normalSubmodule K := fun c =>
      Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hom m)
    have hinj' : ∀ ω ω', ω ∈ normalSubmodule K → ω' ∈ normalSubmodule K → S0.restrictToRelative ω = S0.restrictToRelative ω' → ω = ω' :=
      fun ω ω' h h' hh => congrArg Subtype.val (hbij.1 (a₁ := ⟨ω, h⟩) (a₂ := ⟨ω', h'⟩) hh)
    have hLDe : ∀ l, lieDeriv hext (e l) = ∑ m, (entrywiseDeriv δ P + P * B) l m • om m := by
      intro l
      rw [show e l = ∑ m, P l m • om m from (hP l).symm, lieDeriv_sum_smul]
      simp only [hB, Finset.smul_sum, smul_smul, Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply,
        entrywiseDeriv, add_smul, Finset.sum_smul]
      rw [Finset.sum_comm (f := fun x y => (P l x * B x y) • om y)]
    have hrows : ∀ l, lieDeriv hext (e l) = ∑ m, (Bm * P) l m • om m := by
      intro l
      have h1 : ∑ q, Bm l q • e q = ∑ m, (Bm * P) l m • om m := by
        calc ∑ q, Bm l q • e q = ∑ q, Bm l q • ∑ m, P q m • om m :=
              Finset.sum_congr rfl fun q _ => by rw [hP q]
          _ = ∑ m, (Bm * P) l m • om m := by
              simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
              rw [Finset.sum_comm]
      rw [← h1]
      refine hinj' _ _ (by rw [hLDe]; exact hspan _) (Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (he q).1) ?_
      rw [hkey, restrictToRelative_sum_smul]
      exact Finset.sum_congr rfl fun q _ => by rw [(he q).2]
    have hmat : entrywiseDeriv δ P + P * B = Bm * P := by
      ext l m
      have h1 := (hLDe l).symm.trans (hrows l)
      have h2 : ∑ m, ((entrywiseDeriv δ P + P * B) l m - (Bm * P) l m) • om m = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h2 m)
    have hg : gaugeTransform δ B P = Bm := by
      rw [gaugeTransform, hmat, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one]
    intro l l'
    rw [hg]
    exact (S.fixedByDecompositionGroup_eq_completionIn_and_B_mem_completionIn hC2 hC15 hBas hC10 hstdS hDB).2 l l'

end Foliation.AllRanks.Local.TerminalCase
