import Desingularization.SemistableReduction.TaylorPolydiscs.BoundedOrthonormalFamilies
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

theorem infinite_fin_finsupp_of_pos {m : ℕ} (hm : 0 < m) : Infinite (Fin m →₀ ℕ) :=
  Infinite.of_injective (fun n : ℕ => Finsupp.single (⟨0, hm⟩ : Fin m) n)
    (fun a b h => by simpa using congrArg (fun f : Fin m →₀ ℕ => f ⟨0, hm⟩) h)

theorem mk_nat_arrow_prod_le_mk_mvPowerSeries {m : ℕ} (hm : 0 < m) (P : Type u) :
    Cardinal.mk (ℕ → MvPowerSeries (Fin m) P × MvPowerSeries (Fin m) P) ≤
      Cardinal.mk (MvPowerSeries (Fin m) P) := by
  have := infinite_fin_finsupp_of_pos hm
  have hD : Cardinal.mk (Fin m →₀ ℕ) = Cardinal.mk ((ℕ × Bool) × (Fin m →₀ ℕ)) := by
    rw [Cardinal.mk_eq_aleph0, Cardinal.mk_eq_aleph0]
  obtain ⟨e⟩ := Cardinal.eq.1 hD
  let e1 : (ℕ → MvPowerSeries (Fin m) P × MvPowerSeries (Fin m) P) ≃
      ((ℕ × Bool) → MvPowerSeries (Fin m) P) :=
    (Equiv.arrowCongr (Equiv.refl ℕ)
      (Equiv.boolArrowEquivProd (MvPowerSeries (Fin m) P)).symm).trans
      (Equiv.curry ℕ Bool (MvPowerSeries (Fin m) P)).symm
  let e2 : ((ℕ × Bool) → MvPowerSeries (Fin m) P) ≃ ((ℕ × Bool) × (Fin m →₀ ℕ) → P) :=
    (Equiv.curry (ℕ × Bool) (Fin m →₀ ℕ) P).symm
  let e3 : ((ℕ × Bool) × (Fin m →₀ ℕ) → P) ≃ MvPowerSeries (Fin m) P :=
    Equiv.arrowCongr e.symm (Equiv.refl P)
  exact (Cardinal.mk_congr (e1.trans (e2.trans e3))).le

theorem mk_extensionField_le_mk_mvPowerSeries {p m : ℕ} {P : Type u} [NormedField P] (hm : 0 < m) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) :
    Cardinal.mk G.E ≤ Cardinal.mk (MvPowerSeries (Fin m) P) := by
  have hc : ∀ (x : G.E) (n : ℕ), ∃ ab : G.O × G.O,
      ‖x - G.ψ ab.1 / G.ψ ab.2‖ < 1 / ((n : ℝ) + 1) := by
    intro x n
    obtain ⟨a, b, h⟩ := G.dense x (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨(a, b), h⟩
  choose f hf using hc
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
    have h1 := hf x n
    have h2 := hf y n
    rw [hxy] at h1
    have h3 := norm_sub_le_norm_sub_add_norm_sub x (G.ψ (f y n).1 / G.ψ (f y n).2) y
    rw [norm_sub_rev (G.ψ (f y n).1 / G.ψ (f y n).2) y] at h3
    linarith
  let g : (ℕ → G.O × G.O) → (ℕ → MvPowerSeries (Fin m) P × MvPowerSeries (Fin m) P) :=
    fun s n => (((s n).1 : MvPowerSeries (Fin m) P), ((s n).2 : MvPowerSeries (Fin m) P))
  have hg : Function.Injective g := by
    intro s t h
    funext n
    have hn := congrFun h n
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hn)) (Subtype.ext (congrArg Prod.snd hn))
  exact (Cardinal.mk_le_of_injective hinj).trans
    ((Cardinal.mk_le_of_injective hg).trans (mk_nat_arrow_prod_le_mk_mvPowerSeries hm P))

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
