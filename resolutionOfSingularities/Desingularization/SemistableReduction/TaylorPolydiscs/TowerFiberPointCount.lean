import Desingularization.SemistableReduction.TaylorPolydiscs.ArtinSchreierPointCount
open scoped NNReal Topology
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]

def fiberPoints (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (z : Fin j → P) : Set (Fin j → P) :=
  {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}

lemma mem_fiberPoints {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {z a : Fin j → P} : a ∈ fiberPoints w z ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ mapPoint w a = z := by
  simp only [fiberPoints, Set.mem_ofPred_eq, funext_iff, mapPoint]

lemma eq_of_mapPoint_eq {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) {a b : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b)
    (h : mapPoint v a = mapPoint v b) : a = b := by
  obtain ⟨u, hu, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
  rw [← mapPoint_mapPoint_of_leftInverse (isAdmissible_of_isAutFixingOrigin hv) hu h1 ha, h, mapPoint_mapPoint_of_leftInverse (isAdmissible_of_isAutFixingOrigin hv) hu h1 hb]

lemma encard_artinSchreierSubst_preimage_le (a : Fin j) (π : P) (y : Fin j → P) :
    {b : Fin j → P | InOpenUnitPolydisc b ∧ mapPoint (artinSchreierSubst p a π) b = y}.encard ≤ p := by
  refine (Set.encard_le_encard_of_injOn (f := fun b => b a)
    (t := {x : P | x ^ p - π ^ (p - 1) * x = y a}) ?_ ?_).trans (encard_artinSchreier_solutions_le _ _)
  · intro b hb
    have := congrFun hb.2 a
    rw [mapPoint_artinSchreierSubst a π hb.1] at this; simpa using this
  · intro b hb b' hb' hbb
    funext m
    by_cases h : m = a
    · subst h; exact hbb
    · have e1 := congrFun hb.2 m; have e2 := congrFun hb'.2 m
      rw [mapPoint_artinSchreierSubst a π hb.1] at e1; rw [mapPoint_artinSchreierSubst a π hb'.1] at e2
      simp only [h, if_false] at e1 e2
      rw [e1, e2]

lemma encard_artinSchreierSubst_preimage_eq [IsAlgClosed P] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0) (hπ1 : ‖π‖ < 1)
    {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    {b : Fin j → P | InOpenUnitPolydisc b ∧ mapPoint (artinSchreierSubst p a π) b = y}.encard = p := by
  classical
  have hc1 : ‖π ^ (p - 1)‖ < 1 := by rw [norm_pow]; exact norm_pow_pred_lt_one (p := p) hπ1
  have hset : {b : Fin j → P | InOpenUnitPolydisc b ∧ mapPoint (artinSchreierSubst p a π) b = y} =
      (fun x => Function.update y a x) '' {x : P | x ^ p - π ^ (p - 1) * x = y a} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨b a, ?_, ?_⟩
      · have := congrFun he a; rw [mapPoint_artinSchreierSubst a π hb] at this; simpa using this
      · funext m
        by_cases h : m = a
        · subst h; simp
        · have := congrFun he m; rw [mapPoint_artinSchreierSubst a π hb] at this; simp only [h, if_false] at this
          rw [Function.update_of_ne h, this]
    · rintro ⟨x, hx, rfl⟩
      have hxD : ‖x‖ < 1 := norm_lt_one_of_artinSchreier_eq hc1 (hy a) hx
      have hD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Function.update y a x) := fun m => by
        by_cases h : m = a
        · subst h; simpa using hxD
        · rw [Function.update_of_ne h]; exact hy m
      refine ⟨hD, ?_⟩
      rw [mapPoint_artinSchreierSubst a π hD]
      funext m
      by_cases h : m = a
      · subst h; simpa using hx
      · rw [if_neg h, Function.update_of_ne h]
  rw [hset, Set.InjOn.encard_image, encard_artinSchreier_solutions_eq (pow_ne_zero _ hπ0)]
  intro x _ x' _ hxx
  have := congrFun hxx a
  simpa using this

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]

lemma mapPoint_subst_artinSchreierSubst_subst {w v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (a : Fin j) {π : P} (hπ : ‖π‖ < 1)
    (hv : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 v) {b : Fin j → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    mapPoint (fun m => (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) b =
      mapPoint v (mapPoint (artinSchreierSubst p a π) (mapPoint w b)) := by
  have hA := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  rw [comp_comp_artinSchreierSubst_eq_subst_subst hw a hπ.le, mapPoint_comp hw (isAdmissible_comp hA hv) hb, mapPoint_comp hA hv (inD_mapPoint hw hb)]

theorem encard_fiberPoints_le_pow {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsArtinSchreierTower p r w) (z : Fin j → P) :
    (fiberPoints w z).encard ≤ (p ^ r : ℕ) := by
  induction h generalizing z with
  | base v hv =>
    rw [pow_zero, Nat.cast_one, Set.encard_le_one_iff]
    intro a b ha hb
    rw [mem_fiberPoints] at ha hb
    exact eq_of_mapPoint_eq hv ha.1 hb.1 (ha.2.trans hb.2.symm)
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hwA := isAdmissible_of_isArtinSchreierTower hw
    have hA := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_of_isAutFixingOrigin hv
    rw [pow_succ']
    refine encard_le_mul_of_mapsTo_of_fiber _ {b | InOpenUnitPolydisc b ∧ mapPoint v (mapPoint (artinSchreierSubst p a π) b) = z} (mapPoint w) ?_ ?_ ?_
    · intro x hx; rw [mem_fiberPoints] at hx
      exact ⟨inD_mapPoint hwA hx.1, by rw [← mapPoint_subst_artinSchreierSubst_subst hwA a hπ1 hV hx.1]; exact hx.2⟩
    · by_cases hne : {b | InOpenUnitPolydisc b ∧ mapPoint v (mapPoint (artinSchreierSubst p a π) b) = z}.Nonempty
      · obtain ⟨b0, hb0⟩ := hne
        refine (Set.encard_le_encard fun b hb => ?_).trans (encard_artinSchreierSubst_preimage_le a π (mapPoint (artinSchreierSubst p a π) b0))
        exact ⟨hb.1, eq_of_mapPoint_eq hv (inD_mapPoint hA hb.1) (inD_mapPoint hA hb0.1) (hb.2.trans hb0.2.symm)⟩
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.encard_empty]; exact bot_le
    · intro b _
      refine (Set.encard_le_encard fun x hx => ?_).trans (ih b)
      rw [mem_fiberPoints]; exact ⟨(mem_fiberPoints.1 hx.1).1, hx.2⟩

theorem encard_fiberPoints_eq_pow [IsAlgClosed P] [CharP P p] {r : ℕ} {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsArtinSchreierTower p r w)
    (z : Fin j → P) (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : (fiberPoints w z).encard = (p ^ r : ℕ) := by
  induction h generalizing z with
  | base v hv =>
    obtain ⟨u, hu, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hV := isAdmissible_of_isAutFixingOrigin hv
    have e : fiberPoints v z = {mapPoint u z} := by
      ext a; rw [mem_fiberPoints, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ha, he⟩; rw [← he, mapPoint_mapPoint_of_leftInverse hV hu h1 ha]
      · rintro rfl; exact ⟨inD_mapPoint hu hz, mapPoint_mapPoint_of_leftInverse hu hV h2 hz⟩
    rw [e, Set.encard_singleton, pow_zero, Nat.cast_one]
  | step r w a π v hw hπ0 hπ1 hv ih =>
    have hwA := isAdmissible_of_isArtinSchreierTower hw
    have hA := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ1.le
    have hV := isAdmissible_of_isAutFixingOrigin hv
    obtain ⟨u, hu, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hvy : mapPoint v (mapPoint u z) = z := mapPoint_mapPoint_of_leftInverse hu hV h2 hz
    have ht : {b | InOpenUnitPolydisc b ∧ mapPoint v (mapPoint (artinSchreierSubst p a π) b) = z} = {b | InOpenUnitPolydisc b ∧ mapPoint (artinSchreierSubst p a π) b = mapPoint u z} := by
      ext b; simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨hb, he⟩; refine ⟨hb, ?_⟩; rw [← he, mapPoint_mapPoint_of_leftInverse hV hu h1 (inD_mapPoint hA hb)]
      · rintro ⟨hb, he⟩; exact ⟨hb, by rw [he, hvy]⟩
    rw [pow_succ']
    refine encard_eq_mul_of_mapsTo_of_fiber _ {b | InOpenUnitPolydisc b ∧ mapPoint v (mapPoint (artinSchreierSubst p a π) b) = z} (mapPoint w) ?_ ?_ ?_
    · intro x hx; rw [mem_fiberPoints] at hx
      exact ⟨inD_mapPoint hwA hx.1, by rw [← mapPoint_subst_artinSchreierSubst_subst hwA a hπ1 hV hx.1]; exact hx.2⟩
    · rw [ht]; exact encard_artinSchreierSubst_preimage_eq a hπ0 hπ1 (inD_mapPoint hu hz)
    · intro b hb
      have e : fiberPoints (fun m => (subst w (subst (artinSchreierSubst p a π) (v m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) z ∩
          mapPoint w ⁻¹' {b} = fiberPoints w b := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_fiberPoints]
        constructor
        · rintro ⟨⟨hx, _⟩, hxb⟩; exact ⟨hx, hxb⟩
        · rintro ⟨hx, hxb⟩; exact ⟨⟨hx, by rw [mapPoint_subst_artinSchreierSubst_subst hwA a hπ1 hV hx, hxb]; exact hb.2⟩, hxb⟩
      rw [e]; exact ih b hb.1

end

end Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower
