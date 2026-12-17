import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.DistanceExpansion
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates

variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [Algebra k P] {G : GlobalFrame p j P}
  {β : Fin j → G.O} {Kh : Subfield G.E} {γ : ℝ} (L : Level p G β Kh γ)
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [IsAlgClosed H]

theorem conj_mem {m₀ r : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {c c₂ ρ : ℝ}
    (hF : IsFramed G β k M b) (hsep : IsSeparatedAt G β M b c) (hρ : ρ < 1) (hc₂ : c₂ * c₂ ≤ c)
    (H₀ K : Subfield H) (hH₀K : H₀ ≤ K) (hK : IsClosed (K : Set H)) (hH₀ : IsClosed (H₀ : Set H))
    (hnt : ∃ a ∈ H₀, a ≠ 0 ∧ ‖a‖ ≠ 1)
    (ι : G.E →+* H) (hι : ∀ a, ι a ∈ H₀) (x : Fin j → H) (hx : ∀ m, x m ∈ H₀)
    (hPF : ∀ e T, L.point ι x e T → Desingularization.SemistableReduction.RegularModels.HullDynamics.iso T ∧ (∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) ∧
      (∀ c : P, T (G.ψ (algebraMap P G.O c)) = ι (G.ψ (algebraMap P G.O c))) ∧
      (∀ m, T (G.ψ (β m)) = evalAt x (map ι (L.tn m))))
    (e : Fin j → H) (T : G.E →+* H) (hP : L.point ι x e T)
    (hsepE : ∀ m, IsSeparable H₀ (e m))
    (hT : ∀ a, T a ∈ H₀ ⊔ Subfield.closure (Set.range e))
    (T' : G.E →+* H) (hT' : ∀ a, T' a ∈ K)
    (hb : ∀ s, T (b s) = T' (b s)) (hdl : LengthLe G M T T' c₂) (m : Fin j) : e m ∈ K := by
  have hsepK : ∀ m, IsSeparable K (e m) := fun m => separation_mono hH₀K (hsepE m)
  refine mem_of_roots_eq K (e m) (hsepK m) fun y hy => ?_
  set Lf := IntermediateField.adjoin K (Set.range e) with hLf
  have hK' : ∀ s ∈ Set.range e, _root_.IsIntegral K s ∧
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
  have tr : ∀ (f : series j G.E) (v : H) (hv : v ∈ Lf), evalAt e (map ι f) = v →
      evalAt (fun m' => φR (yL m')) (map ι f) = φR ⟨v, hv⟩ := by
    intro f v hv hev
    have h1 : map valR (map ιL f) = map ι f := by
      rw [← hvι]; ext I; simp [coeff_map]
    have h2 : map φR (map ιL f) = map ι f := by
      rw [← hφι]; ext I; simp [coeff_map]
    rw [← h2]
    refine evalAt_map_eq valR φR hisoR yL (map ιL f) ⟨v, hv⟩ ?_
    rw [h1]; exact hev
  have hP'' : L.point ι x (fun m' => φR (yL m')) (φR.comp TL) := by
    refine ⟨fun m' => ?_, fun m' => ?_, fun a => ?_⟩
    · rw [hisoR]; exact hP.1 m'
    · have hv : evalAt x (map (ι.comp L.σ) (L.s m')) ∈ H₀ :=
        evalAt_mem H₀ hH₀ hx fun I => by rw [coeff_map]; exact hι _
      rw [tr _ _ (memL _ (hH₀K hv)) (hP.2.1 m'), fixR _ (hH₀K hv)]
    · exact (tr _ _ (memT a) (hP.2.2 a).symm).symm
  obtain ⟨hTi, hTd, hTc, hTβ⟩ := hPF e T hP
  obtain ⟨hTi'', hTd'', hTc'', hTβ''⟩ := hPF _ _ hP''
  have hpart : partner G β ρ T (φR.comp TL) := by
    refine ⟨⟨fun a => ⟨hTi a, hTi'' a⟩, fun c => (hTc c).trans (hTc'' c).symm,
      fun m' => (hTβ m').trans (hTβ'' m').symm⟩, fun a => ?_⟩
    have h := IsUltrametricDist.norm_add_le_max ((φR.comp TL) a - ι a) (-(T a - ι a))
    rw [norm_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at h
    exact h.trans (max_le (hTd'' a) (hTd a))
  have hb'' : ∀ s, T (b s) = (φR.comp TL) (b s) := fun s => by
    have h1 : TL (b s) = ⟨T' (b s), memL _ (hT' (b s))⟩ := Subtype.ext (hb s)
    show T (b s) = φR (TL (b s))
    rw [h1, fixR _ (hT' (b s)), hb s]
  have hdl1 : LengthLe G M (valR.comp TL) (valR.comp T'L) c₂ := by rw [hvT, hvT']; exact hdl
  have hdl2 := dist_map_le valR φR hisoR TL T'L hdl1
  rw [hφT'] at hdl2
  have hdl3 : LengthLe G M T (φR.comp TL) c :=
    dist_mono (dist_trans_le hdl (dist_symm hdl2) (det_ne_zero hF T')) hc₂
  have heq := hsep H T (φR.comp TL) ρ hρ hpart hb'' hdl3
  have hu := point_isUnit L hP m
  have hu'' := point_isUnit L hP'' m
  rw [← heq, hu] at hu''
  have hem : e m = φR (yL m) := add_left_cancel hu''
  rw [hem]; exact hφ.symm

end Desingularization.SemistableReduction.RegularModels.HullDynamics.FinitenessEstimates
