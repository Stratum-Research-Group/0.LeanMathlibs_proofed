import Desingularization.SemistableReduction.TaylorPolydiscs.TransitionBoundMap
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound

variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}
  {β : Fin j → G.O} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [IsAlgClosed H]

theorem graphPoint_coord_mem_of_distLe {m₀ r : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {c c₂ ρ : ℝ}
    (hF : Desingularization.NonarchimedeanAnalysis.Polydisc.IsSeparableTriangularFrame G β k M b) (hsep : Desingularization.NonarchimedeanAnalysis.Polydisc.SeparatesPartners G β M b c) (hρ : ρ < 1) (hc₂ : c₂ * c₂ ≤ c)
    (H₀ K : Subfield H) (hH₀K : H₀ ≤ K) (hK : IsClosed (K : Set H)) (hH₀ : IsClosed (H₀ : Set H))
    (hnt : ∃ a ∈ H₀, a ≠ 0 ∧ ‖a‖ ≠ 1)
    (ι : G.E →+* H) (hι : ∀ a, ι a ∈ H₀) (x : Fin j → H) (hx : ∀ m, x m ∈ H₀)
    (hPF : ∀ e T, L.IsGraphPoint ι x e T → Desingularization.SemistableReduction.UniversalPolydiscs.IsIsometric T ∧ (∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) ∧
      (∀ c : P, T (G.ψ (algebraMap P G.O c)) = ι (G.ψ (algebraMap P G.O c))) ∧
      (∀ m, T (G.ψ (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x (map ι (L.tn m))))
    (e : Fin j → H) (T : G.E →+* H) (hP : L.IsGraphPoint ι x e T)
    (hsepE : ∀ m, IsSeparable H₀ (e m))
    (hT : ∀ a, T a ∈ H₀ ⊔ Subfield.closure (Set.range e))
    (T' : G.E →+* H) (hT' : ∀ a, T' a ∈ K)
    (hb : ∀ s, T (b s) = T' (b s)) (hdl : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T T' c₂) (m : Fin j) : e m ∈ K := by
  have hsepK : ∀ m, IsSeparable K (e m) := fun m => isSeparable_of_le hH₀K (hsepE m)
  refine mem_of_forall_root_minpoly_eq K (e m) (hsepK m) fun y hy => ?_
  set Lf := IntermediateField.adjoin K (Set.range e) with hLf
  have hK' : ∀ s ∈ Set.range e, IsIntegral K s ∧
      Polynomial.Splits ((minpoly K s).map (algebraMap K H)) := by
    rintro _ ⟨m', rfl⟩; exact ⟨(hsepK m').isIntegral, IsAlgClosed.splits _⟩
  have hxm : e m ∈ Lf := IntermediateField.subset_adjoin K _ ⟨m, rfl⟩
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval hK' hxm hy
  have : Algebra.IsAlgebraic K Lf := IntermediateField.isAlgebraic_adjoin fun s hs => (hK' s hs).1
  obtain ⟨a₀, ha₀, ha₀0, ha₀1⟩ := hnt
  have hiso : ∀ z : Lf, ‖φ z‖ = ‖(z : H)‖ := norm_algHom_apply K hK ⟨a₀, hH₀K ha₀, ha₀0, ha₀1⟩ Lf φ
  have memL : ∀ z ∈ K, z ∈ Lf := fun z hz => by
    exact IntermediateField.algebraMap_mem Lf (⟨z, hz⟩ : K)
  have memE : ∀ m', e m' ∈ Lf := fun m' => IntermediateField.subset_adjoin K _ ⟨m', rfl⟩
  have memT : ∀ a, T a ∈ Lf := fun a => by
    have hle : H₀ ⊔ Subfield.closure (Set.range e) ≤ Lf.toSubfield :=
      sup_le (fun z hz => memL z (hH₀K hz))
        ((Subfield.closure_le).mpr fun z ⟨m', hm'⟩ => hm' ▸ memE m')
    exact hle (hT a)
  have fix : ∀ z (hz : z ∈ K), φ ⟨z, memL z hz⟩ = z := fun z hz => by
    have h1 : (algebraMap K Lf ⟨z, hz⟩) = ⟨z, memL z hz⟩ := Subtype.ext rfl
    rw [← h1]; exact φ.commutes _
  let valR : Lf →+* H := Lf.val.toRingHom
  let φR : Lf →+* H := φ.toRingHom
  have fixR : ∀ z (hz : z ∈ K), φR ⟨z, memL z hz⟩ = z := fix
  have hisoR : ∀ z, ‖φR z‖ = ‖valR z‖ := hiso
  let ιL : G.E →+* Lf := ι.codRestrict Lf (fun a => memL _ (hH₀K (hι a)))
  let TL : G.E →+* Lf := T.codRestrict Lf memT
  let T'L : G.E →+* Lf := T'.codRestrict Lf (fun a => memL _ (hT' a))
  let yL : Fin j → Lf := fun m' => ⟨e m', memE m'⟩
  have hvι : valR.comp ιL = ι := RingHom.ext fun _ => rfl
  have hφι : φR.comp ιL = ι := RingHom.ext fun a => fixR _ (hH₀K (hι a))
  have hvT : valR.comp TL = T := RingHom.ext fun _ => rfl
  have hvT' : valR.comp T'L = T' := RingHom.ext fun _ => rfl
  have hφT' : φR.comp T'L = T' := RingHom.ext fun a => fixR _ (hT' a)
  have tr : ∀ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (v : H) (hv : v ∈ Lf), Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι f) = v →
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m' => φR (yL m')) (map ι f) = φR ⟨v, hv⟩ := by
    intro f v hv hev
    have h1 : map valR (map ιL f) = map ι f := by
      rw [← hvι]; ext I; simp [coeff_map]
    have h2 : map φR (map ιL f) = map ι f := by
      rw [← hφι]; ext I; simp [coeff_map]
    rw [← h2]
    refine evalAt_map_eq_of_isometric valR φR hisoR yL (map ιL f) ⟨v, hv⟩ ?_
    rw [h1]; exact hev
  have hP'' : L.IsGraphPoint ι x (fun m' => φR (yL m')) (φR.comp TL) := by
    refine ⟨fun m' => ?_, fun m' => ?_, fun a => ?_⟩
    · rw [hisoR]; exact hP.1 m'
    · have hv : Desingularization.NonarchimedeanAnalysis.evalTsum x (map (ι.comp L.σ) (L.s m')) ∈ H₀ :=
        evalAt_mem_of_isClosed H₀ hH₀ hx fun I => by rw [coeff_map]; exact hι _
      rw [tr _ _ (memL _ (hH₀K hv)) (hP.2.1 m'), fixR _ (hH₀K hv)]
    · exact (tr _ _ (memT a) (hP.2.2 a).symm).symm
  obtain ⟨hTi, hTd, hTc, hTβ⟩ := hPF e T hP
  obtain ⟨hTi'', hTd'', hTc'', hTβ''⟩ := hPF _ _ hP''
  have hpart : Desingularization.NonarchimedeanAnalysis.Polydisc.AgreeWithinDistance G β ρ T (φR.comp TL) := by
    refine ⟨⟨fun a => ⟨hTi a, hTi'' a⟩, fun c => (hTc c).trans (hTc'' c).symm,
      fun m' => (hTβ m').trans (hTβ'' m').symm⟩, fun a => ?_⟩
    have h := IsUltrametricDist.norm_add_le_max ((φR.comp TL) a - ι a) (-(T a - ι a))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h
    exact h.trans (max_le (hTd'' a) (hTd a))
  have hb'' : ∀ s, T (b s) = (φR.comp TL) (b s) := fun s => by
    have h1 : TL (b s) = ⟨T' (b s), memL _ (hT' (b s))⟩ := Subtype.ext (hb s)
    show T (b s) = φR (TL (b s))
    rw [h1, fixR _ (hT' (b s)), hb s]
  have hdl1 : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (valR.comp TL) (valR.comp T'L) c₂ := by rw [hvT, hvT']; exact hdl
  have hdl2 := transitionBound_map valR φR hisoR TL T'L hdl1
  rw [hφT'] at hdl2
  have hdl3 : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T (φR.comp TL) c :=
    transitionBound_mono (transitionBound_trans hdl (transitionBound_symm hdl2) (det_map_ne_zero hF T')) hc₂
  have heq := hsep H T (φR.comp TL) ρ hρ hpart hb'' hdl3
  have hu := apply_psi_u_of_isGraphPoint L hP m
  have hu'' := apply_psi_u_of_isGraphPoint L hP'' m
  rw [← heq, hu] at hu''
  have hem : e m = φR (yL m) := add_left_cancel hu''
  rw [hem]; exact hφ.symm

end Desingularization.SemistableReduction.UniversalPolydiscs.TransitionBound
