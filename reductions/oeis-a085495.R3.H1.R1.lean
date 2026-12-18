import OMAReductions.R_oeis_a085495_R3

-- Credit: @Hilbert-1205
-- Bounded rational models and cyclotomic certificates in small degrees.
namespace OMA.R_oeis_a085495_R3_H1_R1
open Matrix Module Polynomial

lemma integral_basis {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) [Finite G] :
    ∃ B : Basis (Fin n) ℚ (Fin n → ℚ), ∀ g : G, ∀ i j, ∃ z : ℤ,
      LinearMap.toMatrix B B g.val.val.mulVecLin i j = (z : ℚ) := by
  classical
  let e := Pi.basisFun ℚ (Fin n)
  let f : G × Fin n → (Fin n → ℚ) := fun p => p.1.val.val *ᵥ e p.2
  let L := Submodule.span ℤ (Set.range f)
  have full : Submodule.span ℚ (L : Set (Fin n → ℚ)) = ⊤ := by
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨(1,i),?_⟩
    change (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ e i = e i
    exact Matrix.one_mulVec _
  let : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span (Set.finite_range f),full⟩
  have stable (g : G) : L ≤ L.comap (g.val.val.mulVecLin.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨h,i⟩,rfl⟩
    change g.val.val *ᵥ h.val.val *ᵥ e i ∈ L
    rw [Matrix.mulVec_mulVec]
    exact Submodule.subset_span ⟨(g*h,i),rfl⟩
  let b := Module.finBasisOfFinrankEq ℤ L
    ((Submodule.IsLattice.finrank_of_pi ℚ L).trans (Fintype.card_fin n))
  let B := b.extendOfIsLattice ℚ
  refine ⟨B,?_⟩
  intro g i j
  rw [LinearMap.toMatrix_apply]
  let x : L := ⟨g.val.val.mulVecLin (B j),stable g (by
    simp only [B,Basis.extendOfIsLattice_apply]
    exact (b j).property)⟩
  refine ⟨b.repr x i,?_⟩
  change B.repr x.val i = _
  have eq : x.val = ∑ k, b.repr x k • B k := by
    simpa only [B,Basis.extendOfIsLattice_apply,Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using congrArg (fun v : L => v.val) (b.sum_repr x).symm
  rw [eq,map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp [smul_ite]

/-- A simultaneous approximation with a common positive denominator. -/
lemma boxes {n : ℕ} (hn : 0 < n) (c : Fin n → ℚ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧ ∃ z : Fin n → ℤ,
      ∀ i, (n : ℚ) * |(q : ℚ)*c i - (z i : ℚ)| < 1 := by
  let Slots := Fin (n^n+1)
  let t (a : Slots) (i : Fin n) := (a.val : ℚ)*c i
  let u (a : Slots) (i : Fin n) := (n : ℚ)*Int.fract (t a i)
  have pos (a i) : 0 ≤ u a i := mul_nonneg (by positivity) (Int.fract_nonneg _)
  let f : Slots → Fin n → Fin n := fun a i => ⟨⌊u a i⌋₊,(Nat.floor_lt (pos a i)).mpr
    (by simpa only [mul_one] using
      mul_lt_mul_of_pos_left (Int.fract_lt_one (t a i)) (show (0:ℚ) < n by positivity))⟩
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [Slots])
  obtain ⟨x,y,hxy,eq⟩ : ∃ x y : Slots, y.val < x.val ∧ f x = f y := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨b,a,h,e.symm⟩
    · exact ⟨a,b,h,e⟩
  refine ⟨x.val-y.val,by omega,by omega,fun i => ⌊t x i⌋ - ⌊t y i⌋,fun i => ?_⟩
  have he : ⌊u x i⌋₊ = ⌊u y i⌋₊ := congrArg Fin.val (congrFun eq i)
  have h : |u x i - u y i| < 1 := by
    apply abs_lt.mpr
    have hx := Nat.floor_le (pos x i)
    have hy := Nat.floor_le (pos y i)
    have ax := Nat.lt_floor_add_one (u x i)
    have ay := Nat.lt_floor_add_one (u y i)
    rw [he] at hx ax
    constructor <;> linarith
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℚ) n),← abs_mul]
  have eqi : (n : ℚ)*(((x.val-y.val : ℕ) : ℚ)*c i -
      ((⌊t x i⌋ - ⌊t y i⌋ : ℤ) : ℚ)) = u x i - u y i := by
    simp only [u,t,Int.fract,Nat.cast_sub hxy.le,Int.cast_sub]
    ring
  rw [eqi]
  exact h

lemma orbit_basis {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤)
    (v : Fin n → ℚ) (nv : v ≠ 0) :
    ∃ C : Basis (Fin n) ℚ (Fin n → ℚ),
      (∀ j, ∃ g : G, g.val.val *ᵥ v = C j) ∧
      ∀ (g : G) (i : Fin n), |C.repr (g.val.val *ᵥ v) i| ≤ 1 := by
  classical
  let w (g : G) := g.val.val *ᵥ v
  let S := Set.range w
  have stable (g : G) : (Submodule.span ℚ S).map g.val.val.mulVecLin ≤ Submodule.span ℚ S := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨g*h,(mulVec_mulVec v g.val.val h.val.val).symm⟩
  have sp : Submodule.span ℚ S = ⊤ := by
    apply (irr _ stable).resolve_left
    intro z
    have h : w 1 ∈ Submodule.span ℚ S := Submodule.subset_span ⟨1,rfl⟩
    rw [z] at h
    have h1 : (1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ v = 0 := h
    exact nv ((one_mulVec v).symm.trans h1)
  let b := Pi.basisFun ℚ (Fin n)
  have exists_good : ∃ f : Fin n → G, b.det (w ∘ f) ≠ 0 := by
    obtain ⟨s,sub,se,li⟩ := exists_linearIndependent ℚ S
    let e := Basis.mk li (show ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) by
      rw [Subtype.range_coe,se,sp])
    have : Finite s := (Set.finite_range w).subset sub
    let _ := Fintype.ofFinite s
    let j := Fintype.equivOfCardEq (show Fintype.card s = Fintype.card (Fin n) by
      rw [← finrank_eq_card_basis e]; simp)
    choose r hr using fun i : Fin n => (show ∃ g, w g = (j.symm i).val from sub (j.symm i).property)
    have eq : w ∘ r = ⇑(e.reindex j) := by
      funext i
      rw [Function.comp_apply,hr,Basis.reindex_apply]
      simp [e]
    exact ⟨r,by rw [eq]; exact (b.isUnit_det _).ne_zero⟩
  let _ := Fintype.ofFinite G
  obtain ⟨f,_,best⟩ := Finset.univ.exists_max_image (fun f : Fin n → G => |b.det (w ∘ f)|)
    Finset.univ_nonempty
  obtain ⟨j,hj⟩ := exists_good
  have hpos : 0 < |b.det (w ∘ f)| := (abs_pos.mpr hj).trans_le (best j (Finset.mem_univ _))
  obtain ⟨li,full⟩ := (b.is_basis_iff_det (v := w ∘ f)).mpr
    (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let C := Basis.mk li full.ge
  refine ⟨C,fun i => ⟨f i,by simp [C,w]⟩,fun g i => ?_⟩
  have ev := LinearMap.congr_fun (b.det_smul_mk_coord_eq_det_update li full.ge i) (w g)
  change b.det (w ∘ f) * C.repr (w g) i = b.det (Function.update (w ∘ f) i (w g)) at ev
  have e : Function.update (w ∘ f) i (w g) = w ∘ Function.update f i g := by
    funext k
    by_cases h : k = i <;> simp [h]
  apply le_of_mul_le_mul_left _ hpos
  change |b.det (w ∘ f)| * |C.repr (w g) i| ≤ _
  rw [mul_one,← abs_mul,ev,e]
  exact best _ (Finset.mem_univ _)

lemma short_orbit {n : ℕ} (hn : 0 < n) (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (B : Basis (Fin n) ℚ (Fin n → ℚ))
    (intB : ∀ g : G, ∀ i j, ∃ z : ℤ, LinearMap.toMatrix B B g.val.val.mulVecLin i j = (z : ℚ)) :
    ∃ v : Fin n → ℚ, v ≠ 0 ∧ ∃ r : ℕ, 0 < r ∧
      (∀ g : G, ∀ i, ∃ z : ℤ, B.repr (g.val.val *ᵥ v) i = (z : ℚ) ∧ |z| ≤ (r : ℤ)) ∧
      ∀ w : Fin n → ℚ, (∀ g : G, ∀ i, ∃ z : ℤ,
        B.repr (g.val.val *ᵥ w) i = (z : ℚ) ∧ |(z : ℚ)| < (r : ℚ)) → w = 0 := by
  classical
  let _ := Fintype.ofFinite G
  let j : Fin n := ⟨0,hn⟩
  let P (r : ℕ) := ∃ v : Fin n → ℚ, v ≠ 0 ∧ ∀ g : G, ∀ i, ∃ z : ℤ,
    B.repr (g.val.val *ᵥ v) i = (z : ℚ) ∧ |z| ≤ (r : ℤ)
  have ex : ∃ r, P r := by
    choose z hz using fun (g : G) i => intB g i j
    let m (t : G × Fin n) := (z t.1 t.2).natAbs
    refine ⟨Finset.univ.sup m,B j,B.ne_zero j,fun g i => ⟨z g i,?_,?_⟩⟩
    · simpa only [LinearMap.toMatrix_apply,mulVecLin_apply] using hz g i
    · have h := Finset.le_sup (f := m) (Finset.mem_univ (g,i))
      change (z g i).natAbs ≤ _ at h
      rw [abs_le]
      omega
  let r := Nat.find ex
  obtain ⟨v,nv,hv⟩ := Nat.find_spec ex
  have pos : 0 < r := by
    by_contra! hh
    apply nv
    apply B.repr.injective
    ext i
    obtain ⟨z,e,hz⟩ := hv 1 i
    change |z| ≤ (r : ℤ) at hz
    rw [abs_le] at hz
    have ez : z = 0 := by omega
    change B.repr ((1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ v) i = _ at e
    simpa [ez] using e
  refine ⟨v,nv,r,pos,hv,?_⟩
  intro w hw
  by_contra nw
  have bad : P (r-1) := by
    refine ⟨w,nw,fun g i => ?_⟩
    obtain ⟨z,e,hz⟩ := hw g i
    have t : |z| < (r : ℤ) := by exact_mod_cast hz
    exact ⟨z,e,by omega⟩
  have le : r ≤ r-1 := Nat.find_min' ex bad
  omega

lemma small_sum {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (c y : Fin n → ℚ)
    (hc : ∀ i, (n : ℚ)*|c i| < 1) (hy : ∀ i, |y i| ≤ (r : ℚ)) :
    |∑ i, c i * y i| < (r : ℚ) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have np : 0 < (n : ℚ) := by positivity
  apply lt_of_mul_lt_mul_left _ np.le
  calc
    _ ≤ (n : ℚ) * ∑ i, |c i * y i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) np.le
    _ = ∑ i, (n : ℚ) * |c i| * |y i| := by simp only [Finset.mul_sum,abs_mul,mul_assoc]
    _ < ∑ _i : Fin n, (r : ℚ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact (mul_le_mul_of_nonneg_left (hy i) (by positivity : 0 ≤ (n : ℚ)*|c i|)).trans_lt
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right (hc i) (by positivity : 0 < (r : ℚ)))
    _ = _ := by simp

/-- A finite grid for rational irreducible groups. Take a shortest
integral orbit in an invariant sup norm and then a maximum-volume
ordered basis from that orbit. Each column has a common denominator
at most n^n. This does not assume a list of group representatives. -/
lemma grid {n : ℕ} (hn : 0 < n) (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (B : Basis (Fin n) ℚ (Fin n → ℚ))
    (intB : ∀ g : G, ∀ i j, ∃ z : ℤ, LinearMap.toMatrix B B g.val.val.mulVecLin i j = (z : ℚ))
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) :
    ∃ C : Basis (Fin n) ℚ (Fin n → ℚ), ∀ g : G, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧
        (q : ℚ) * LinearMap.toMatrix C C g.val.val.mulVecLin i j = (z : ℚ) := by
  classical
  obtain ⟨v,nv,r,hr,hv,minimal⟩ := short_orbit hn G B intB
  obtain ⟨C,col,unit⟩ := orbit_basis G irr v nv
  have bound (x : Fin n → ℚ) (h : ∃ g : G, g.val.val *ᵥ v = x) (g : G) (i : Fin n) :
      ∃ z : ℤ, B.repr (g.val.val *ᵥ x) i = (z : ℚ) ∧ |z| ≤ (r : ℤ) := by
    obtain ⟨k,rfl⟩ := h
    rw [mulVec_mulVec]
    exact hv (g*k) i
  refine ⟨C,fun g j => ?_⟩
  obtain ⟨k,hk⟩ := col j
  let x := g.val.val *ᵥ C j
  have e : (g*k).val.val *ᵥ v = x := by
    change (g.val.val*k.val.val) *ᵥ v = _
    rw [← mulVec_mulVec,hk]
  let c : Fin n → ℚ := C.repr x
  obtain ⟨q,hq,hmax,z,hz⟩ := boxes hn c
  let w := (q : ℚ) • x - ∑ i, (z i : ℚ) • C i
  have zero : w = 0 := by
    apply minimal
    intro u t
    let L := (B.coord t).comp u.val.val.mulVecLin
    obtain ⟨a,ha,_⟩ := bound x ⟨g*k,e⟩ u t
    choose y hy byy using fun i => bound _ (col i) u t
    change L x = (a : ℚ) at ha
    change ∀ i, L (C i) = (y i : ℚ) at hy
    have calcL : L w = (((q : ℤ)*a - ∑ i, z i * y i : ℤ) : ℚ) := by
      simp only [w,map_sub,map_smul,map_sum,ha,hy,smul_eq_mul]
      push_cast
      rfl
    refine ⟨_,calcL,?_⟩
    rw [← calcL]
    have form : L w = ∑ i, ((q : ℚ)*c i - (z i : ℚ)) * (y i : ℚ) := by
      have rep : L x = ∑ i, c i * (y i : ℚ) := by
        simpa only [map_sum,map_smul,hy,smul_eq_mul,c] using
          (congrArg L (C.sum_repr x)).symm
      simp only [w,map_sub,map_smul,map_sum,rep,hy,smul_eq_mul,Finset.mul_sum,
        sub_mul,Finset.sum_sub_distrib,mul_assoc]
    rw [form]
    exact small_sum hn hr _ _ hz (fun i => by exact_mod_cast byy i)
  refine ⟨q,hq,hmax,fun i => ⟨z i,?_⟩⟩
  have eq : (q : ℚ) * c i = (z i : ℚ) := by
    have h := congrArg (C.coord i) (sub_eq_zero.mp zero)
    simpa [c,Basis.coord_apply, Finsupp.single_apply] using h
  refine ⟨?_,by rw [LinearMap.toMatrix_apply,mulVecLin_apply]; exact eq⟩
  have u1 : |c i| ≤ 1 := by simpa only [e] using unit (g*k) i
  have h : |(z i : ℚ)| ≤ (q : ℚ) := by
    rw [← eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) u1
  exact_mod_cast h

lemma finite_grid (n : ℕ) :
    {u : GL (Fin n) ℚ | ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*u.val i j = (z : ℚ)}.Finite := by
  let S := Set.Icc (1 : ℕ) (n^n)
  let T := Set.Icc (-(↑(n^n) : ℤ)) (↑(n^n) : ℤ)
  let R := Set.range fun v : S × T => ((v.2.val : ℚ) / (v.1.val : ℚ))
  have fin : R.Finite := Set.finite_range _
  have rows : {f : Fin n → ℚ | ∀ j, f j ∈ R}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin n => R) (fun _ => fin)
  have mats : {A : Fin n → Fin n → ℚ | ∀ i j, A i j ∈ R}.Finite :=
    Set.Finite.pi' (t := fun _ : Fin n => {f : Fin n → ℚ | ∀ j, f j ∈ R}) (fun _ => rows)
  let f : GL (Fin n) ℚ → Fin n → Fin n → ℚ := fun u i j => u.val i j
  have inj : Function.Injective f := by
    intro u v e
    exact Units.ext (Matrix.ext fun i j => congrFun (congrFun e i) j)
  apply (mats.preimage inj.injOn).subset
  intro u h i j
  obtain ⟨q,qp,qm,col⟩ := h j
  obtain ⟨z,hz,e⟩ := col i
  rw [abs_le] at hz
  refine ⟨(⟨q,qp,qm⟩,⟨z,?_,?_⟩),?_⟩
  · omega
  · omega
  · exact (div_eq_iff (by positivity : (q : ℚ) ≠ 0)).mpr
      (e.symm.trans (mul_comm ..))

lemma finite_family (n : ℕ) :
    {G : Subgroup (GL (Fin n) ℚ) | ∀ g : G, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)}.Finite := by
  let f : Subgroup (GL (Fin n) ℚ) → Set (GL (Fin n) ℚ) := fun G => G
  have inj : Function.Injective f := SetLike.coe_injective
  apply ((finite_grid n).powerset.preimage inj.injOn).subset
  exact fun _ hg g h => hg ⟨g,h⟩

lemma put_on_grid {n : ℕ} (hn : 0 < n) (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) :
    ∃ S : GL (Fin n) ℚ, ∀ g : G.map (MulAut.conj S).toMonoidHom, ∀ j, ∃ q : ℕ,
      0 < q ∧ q ≤ n^n ∧ ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ) := by
  obtain ⟨B,intB⟩ := integral_basis G
  obtain ⟨C,hc⟩ := grid hn G B intB irr
  let e := Pi.basisFun ℚ (Fin n)
  let S : GL (Fin n) ℚ := ⟨C.toMatrix e,e.toMatrix C,
    C.toMatrix_mul_toMatrix_flip e,e.toMatrix_mul_toMatrix_flip C⟩
  refine ⟨S,?_⟩
  rintro ⟨_,g,hg,rfl⟩ j
  have base : LinearMap.toMatrix e e g.val.mulVecLin = g.val := by
    ext i j
    simp [e]
  have eq : C.toMatrix e * g.val * e.toMatrix C = LinearMap.toMatrix C C g.val.mulVecLin :=
    by simpa only [base] using
      basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix C e C e g.val.mulVecLin
  change ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧ ∀ i, ∃ z : ℤ,
    |z| ≤ (q : ℤ) ∧ (q : ℚ)*(C.toMatrix e*g.val*e.toMatrix C) i j = (z : ℚ)
  rw [eq]
  exact hc ⟨g,hg⟩ j

lemma map_finite {U : Type} [Group U] (G : Subgroup U) [Finite G] (a : MulAut U) :
    Finite (G.map a.toMonoidHom) :=
  Finite.of_equiv G (G.equivMapOfInjective a.toMonoidHom a.injective).toEquiv

lemma map_back {U : Type} [Group U] (G : Subgroup U) (a : MulAut U) :
    (G.map a.toMonoidHom).map a.symm.toMonoidHom = G := by
  rw [Subgroup.map_map]
  have e : a.symm.toMonoidHom.comp a.toMonoidHom = MonoidHom.id U :=
    MonoidHom.ext fun x => a.symm_apply_apply x
  rw [e,Subgroup.map_id]

lemma maximal_map {U : Type} [Group U] {G : Subgroup U}
    (maxG : ∀ K : Subgroup U, Finite K → ¬ G < K) (a : MulAut U) :
    ∀ K : Subgroup U, Finite K → ¬ G.map a.toMonoidHom < K := by
  intro K fin h
  apply maxG (K.map a.symm.toMonoidHom) (map_finite K a.symm)
  have le := Subgroup.map_mono (f := a.symm.toMonoidHom) h.le
  rw [map_back] at le
  apply lt_of_le_of_ne le
  intro e
  apply h.ne
  apply Subgroup.map_injective (f := a.symm.toMonoidHom) a.symm.injective
  rwa [map_back]

lemma irr_conj {n : ℕ} (G : Subgroup (GL (Fin n) ℚ))
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤)
    (S : GL (Fin n) ℚ) (W : Submodule ℚ (Fin n → ℚ))
    (st : ∀ g : G.map (MulAut.conj S).toMonoidHom, W.map g.val.val.mulVecLin ≤ W) :
    W = ⊥ ∨ W = ⊤ := by
  let f := S.val.mulVecLin
  have onto : Function.Surjective f := by
    intro y
    refine ⟨S.inv *ᵥ y,?_⟩
    change S.val *ᵥ S.inv *ᵥ y = _
    rw [mulVec_mulVec,S.val_inv,one_mulVec]
  have stable (g : G) : (W.comap f).map g.val.val.mulVecLin ≤ W.comap f := by
    rintro _ ⟨v,hv,rfl⟩
    change f (g.val.val.mulVecLin v) ∈ W
    apply st ⟨_,g.val,g.property,rfl⟩
    refine ⟨f v,hv,?_⟩
    change (S.val*g.val.val*S.inv) *ᵥ S.val *ᵥ v = S.val *ᵥ g.val.val *ᵥ v
    rw [mulVec_mulVec,mul_assoc _ S.inv,S.inv_val,mul_one,mulVec_mulVec]
  rcases irr _ stable with bot|top
  · left
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨v,rfl⟩ := onto y
    have hv : v ∈ W.comap f := hy
    rw [bot] at hv
    exact (show v = 0 from hv) ▸ map_zero f
  · right
    apply top_unique
    intro y _
    obtain ⟨v,rfl⟩ := onto y
    exact show v ∈ W.comap f by rw [top]; exact Submodule.mem_top

/-- In an irreducible source, a nonzero intertwiner is invertible. -/
lemma enlarge {n : ℕ} (G K : Subgroup (GL (Fin n) ℚ)) [Finite K]
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤)
    (bigger : Nat.card G < Nat.card K) (φ : G →* K)
    (A : Matrix (Fin n) (Fin n) ℚ) (ne : A ≠ 0)
    (act : ∀ g : G, (φ g).val.val * A = A * g.val.val) :
    ∃ S : GL (Fin n) ℚ, G < K.map (MulAut.conj S).toMonoidHom := by
  have ker : LinearMap.ker A.mulVecLin = ⊥ := by
    apply (irr _ ?_).resolve_right
    · intro top
      apply ne
      apply Matrix.mulVec_injective
      funext v
      have hv : v ∈ LinearMap.ker A.mulVecLin := by rw [top]; exact Submodule.mem_top
      rw [zero_mulVec]
      exact hv
    · intro g
      rintro _ ⟨v,hv,rfl⟩
      change A *ᵥ g.val.val *ᵥ v = 0
      rw [mulVec_mulVec,← act,← mulVec_mulVec,show A *ᵥ v = 0 from hv,mulVec_zero]
  have u : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp ker)
  let S : GL (Fin n) ℚ := u.unit⁻¹
  refine ⟨S,lt_of_le_of_ne ?_ ?_⟩
  · intro g hg
    refine ⟨(φ ⟨g,hg⟩).val,(φ ⟨g,hg⟩).property,?_⟩
    have eq : (φ ⟨g,hg⟩).val * u.unit = u.unit * g := Units.ext (act ⟨g,hg⟩)
    change u.unit⁻¹*(φ ⟨g,hg⟩).val*(u.unit⁻¹)⁻¹ = g
    rw [inv_inv,mul_assoc,eq,inv_mul_cancel_left]
  · intro he
    have size := Nat.card_congr (K.equivMapOfInjective
      (MulAut.conj S).toMonoidHom (MulAut.conj S).injective).toEquiv
    exact bigger.ne ((congrArg (fun U : Subgroup (GL (Fin n) ℚ) => Nat.card U) he).trans size.symm)

/-- Test each larger candidate using only homomorphisms of finite groups
and averages of matrix units. This removes the search for a conjugator. -/
lemma average_test {n : ℕ} (G K : Subgroup (GL (Fin n) ℚ)) [Fintype G] [Finite K]
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) :
    (∀ S : GL (Fin n) ℚ, ¬ G < K.map (MulAut.conj S).toMonoidHom) ↔
    (Nat.card G < Nat.card K → ∀ (φ : G →* K) (i j : Fin n),
      ∑ g : G, (φ g).val.val * Matrix.single i j 1 * g.val.inv = 0) := by
  classical
  let avg (φ : G →* K) (A : Matrix (Fin n) (Fin n) ℚ) :=
    ∑ g : G, (φ g).val.val * A * g.val.inv
  constructor
  · intro no bigger φ i j
    let A := Matrix.single i j (1 : ℚ)
    by_contra ne
    apply (not_exists.mpr no)
    apply enlarge G K irr bigger φ (avg φ A) ne
    intro x
    unfold avg
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Fintype.sum_equiv (Equiv.mulLeft x)
    intro g
    change _ = (φ (x*g)).val.val * A * (x*g).val.inv * x.val.val
    rw [map_mul]
    have e : (x*g).val.inv * x.val.val = g.val.inv :=
      congrArg (fun u : G => u.val.val) (show (x*g)⁻¹*x = g⁻¹ by group)
    change _ = ((φ x).val.val * (φ g).val.val) * A * (x*g).val.inv * x.val.val
    rw [mul_assoc _ (x*g).val.inv,e]
    simp only [mul_assoc]
  · intro test S lt
    have sc := Nat.card_congr (K.equivMapOfInjective
      (MulAut.conj S).toMonoidHom (MulAut.conj S).injective).toEquiv
    have f := map_finite K (MulAut.conj S)
    have big : Nat.card G < Nat.card K := by
      rw [sc]
      exact lt_of_not_ge fun ge => lt.ne (Subgroup.eq_of_le_of_card_ge lt.le ge)
    let ρ := (MulAut.conj S).symm.toMonoidHom.comp G.subtype
    have land (g : G) : ρ g ∈ K := by
      obtain ⟨k,hk,e⟩ := lt.le g.property
      change (MulAut.conj S).symm g.val ∈ K
      change MulAut.conj S k = g.val at e
      rwa [← e,MulEquiv.symm_apply_apply]
    let φ := ρ.codRestrict K land
    have vanish (A : Matrix (Fin n) (Fin n) ℚ) : avg φ A = 0 := by
      have ev (i j : Fin n) : avg φ (Matrix.single i j (A i j)) = 0 := by
        have e : Matrix.single i j (A i j) = (A i j) • Matrix.single i j (1 : ℚ) := by
          rw [Matrix.smul_single,smul_eq_mul,mul_one]
        unfold avg
        rw [e]
        simp only [Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,test big φ i j,smul_zero]
      conv_lhs => arg 2; rw [Matrix.matrix_eq_sum_single A]
      unfold avg at ev ⊢
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun j _ => ev i j)
    have ev (g : G) : (φ g).val.val * S.inv * g.val.inv = S.inv := by
      have e : (φ g).val * S⁻¹ * g.val⁻¹ = S⁻¹ := by
        change (S⁻¹*g.val*S)*S⁻¹*g.val⁻¹ = S⁻¹
        group
      exact congrArg Units.val e
    have h := vanish S.inv
    simp only [avg,ev,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℚ] at h
    have nz : S.inv ≠ 0 := by
      intro z
      have empty : IsEmpty (Fin n) := by
        by_contra! ne
        have em := S.inv_val
        rw [z,zero_mul] at em
        exact zero_ne_one em
      have sub : Subsingleton (GL (Fin n) ℚ) := ⟨fun a b => Units.ext (Matrix.ext fun i => isEmptyElim i)⟩
      exact lt.not_ge (fun a _ => (Subsingleton.elim a 1).symm ▸ G.one_mem)
    exact nz ((smul_eq_zero.mp h).resolve_left (by exact_mod_cast Fintype.card_ne_zero))


/-- On irreducible groups it suffices to compare against rational
conjugates of members of the same finite family. -/
lemma maximal_test {n : ℕ} (hn : 0 < n) (G : Subgroup (GL (Fin n) ℚ))
    (irr : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) :
    (∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K) ↔
    (∀ K : Subgroup (GL (Fin n) ℚ),
      (∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
        ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
      ∀ S : GL (Fin n) ℚ, ¬ G < K.map (MulAut.conj S).toMonoidHom) := by
  constructor
  · intro h K test S
    have fin : Finite K :=
      (finite_grid n).subset (show (K : Set (GL (Fin n) ℚ)) ⊆ _ from fun g hg => test ⟨g,hg⟩)
    exact h _ (map_finite K (MulAut.conj S))
  · intro h K fin lt
    have ik (W : Submodule ℚ (Fin n → ℚ)) (st : ∀ g : K, W.map g.val.val.mulVecLin ≤ W) :
        W = ⊥ ∨ W = ⊤ := irr W (fun g => st ⟨g.val,lt.le g.property⟩)
    obtain ⟨S,hs⟩ := put_on_grid hn K ik
    have e := h _ hs S⁻¹
    rw [map_inv] at e
    exact e ((map_back K (MulAut.conj S)).symm ▸ lt)

lemma bounded_model {n : ℕ} (hn : 0 < n) (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (hd : ∀ x : G, GeneralLinearGroup.det x.val = 1)
    (hm : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K)
    (hi : ∀ W : Submodule ℚ (Fin n → ℚ),
      (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) :
    ∃ H : Subgroup (GL (Fin n) ℚ), Nat.card G = Nat.card H ∧
      (∀ x : H, GeneralLinearGroup.det x.val = 1) ∧
      (∀ g : H, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
        ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) ∧
      (∀ K : Subgroup (GL (Fin n) ℚ),
        (∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
          ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
        ∀ S : GL (Fin n) ℚ, ¬ H < K.map (MulAut.conj S).toMonoidHom) ∧
      (∀ W : Submodule ℚ (Fin n → ℚ),
        (∀ g : H, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) := by
  obtain ⟨S,hs⟩ := put_on_grid hn G hi
  let a := MulAut.conj S
  refine ⟨G.map a.toMonoidHom,Nat.card_congr
    (G.equivMapOfInjective a.toMonoidHom a.injective).toEquiv,?_,hs,
    (maximal_test hn _ (irr_conj G hi S)).mp (maximal_map hm a),irr_conj G hi S⟩
  rintro ⟨_,g,hg,rfl⟩
  change GeneralLinearGroup.det (S*g*S⁻¹) = 1
  rw [map_mul,map_mul,map_inv,show GeneralLinearGroup.det g = 1 from hd ⟨g,hg⟩,
    mul_one,mul_inv_cancel]

-- Adapted from nixhound, reduction oeis-a085495.R2, from SL to GL.
lemma excluded {n : ℕ} (G : Subgroup (GL (Fin n) ℚ)) [Finite G]
    (hd : ∀ x : G, GeneralLinearGroup.det x.val = 1)
    (hm : ∀ K : Subgroup (GL (Fin n) ℚ), Finite K → ¬ G < K)
    (r : GL (Fin n) ℚ) (square : r*r = 1) (dr : GeneralLinearGroup.det r = -1)
    (normalizes : ∀ x : G, ∃ y : G, r*x.val = y.val*r) : False := by
  classical
  have invr : r⁻¹ = r := inv_eq_of_mul_eq_one_right square
  let f := G.subtype
  let K : Subgroup (GL (Fin n) ℚ) := {
    carrier := {z | ∃ u, z=f u ∨ z=f u*r}
    one_mem' := ⟨1,Or.inl f.map_one.symm⟩
    mul_mem' := by
      rintro _ _ ⟨i,hi|hi⟩ ⟨j,hj|hj⟩ <;> subst_vars
      · exact ⟨i*j,Or.inl (map_mul ..).symm⟩
      · exact ⟨i*j,Or.inr (by rw [map_mul,mul_assoc])⟩
      · obtain ⟨t,ht⟩ := normalizes j
        change r*f j = f t*r at ht
        exact ⟨i*t, Or.inr (by rw [mul_assoc,ht,map_mul,mul_assoc])⟩
      · obtain ⟨t,ht⟩ := normalizes j
        change r*f j = f t*r at ht
        exact ⟨i*t, Or.inl (by rw [←mul_assoc (f i*r),mul_assoc (f i) r,ht,
          ←mul_assoc (f i),mul_assoc _ r,square,mul_one,map_mul])⟩
    inv_mem' := by
      rintro _ ⟨i,hi|hi⟩ <;> subst_vars
      · exact ⟨i⁻¹,Or.inl (map_inv ..).symm⟩
      · obtain ⟨t,ht⟩ := normalizes i⁻¹
        change r*f i⁻¹ = f t*r at ht
        exact ⟨t,Or.inr (by rw [_root_.mul_inv_rev,invr,← map_inv,ht])⟩ }
  have fin : Finite K := by
    let e : G ⊕ G → K := Sum.elim (fun h => ⟨f h,h,Or.inl rfl⟩)
      (fun h => ⟨f h*r,h,Or.inr rfl⟩)
    apply Finite.of_surjective e
    rintro ⟨v,u,hu|hu⟩
    · exact ⟨Sum.inl u,Subtype.ext hu.symm⟩
    · exact ⟨Sum.inr u,Subtype.ext hu.symm⟩
  apply hm K fin
  apply lt_of_le_not_ge
  · exact fun g hg => ⟨⟨g,hg⟩,Or.inl rfl⟩
  · intro h
    have hr : r ∈ K := ⟨1,Or.inr (by rw [map_one, one_mul])⟩
    have hbad := dr.symm.trans (hd ⟨r,h hr⟩)
    have hh := congrArg Units.val hbad
    norm_num at hh

lemma cyclo_sign (l : List ℕ) :
    ((l.map fun m => cyclotomic m ℚ).prod).eval 0 = (-1 : ℚ) ^ l.count 1 := by
  induction l with
  | nil => simp
  | cons m l ih =>
    rw [List.map_cons,List.prod_cons,eval_mul,ih]
    by_cases h : m = 1
    · subst m
      simp [cyclotomic_one,pow_succ,mul_comm]
    · have hc : (cyclotomic m ℚ).eval 0 = 1 := by
        by_cases hz : m = 0
        · simp [hz]
        rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℚ (by omega)]
      simp [hc,h]

lemma audit {n : ℕ} {G : Subgroup (GL (Fin n) ℚ)}
    (hd : ∀ x : G, GeneralLinearGroup.det x.val = 1) (he : Even n)
    {rows : List (ℕ × List ℕ)}
    (found : ∃ l : List ℕ, (Nat.card G,l) ∈ rows ∧
      ∃ g : G, g.val.val.charpoly = (l.map fun m => cyclotomic m ℚ).prod)
    (ok : rows.all (fun p => decide (p.2.count 1 % 2 = 1 ∨
      ((n = 8 ∨ n = 10) ∧ p.1 ≤ 28800))) = true) :
    (n = 8 ∨ n = 10) ∧ Nat.card G ≤ 28800 := by
  obtain ⟨l,hl,g,hg⟩ := found
  have t := of_decide_eq_true (List.all_eq_true.mp ok _ hl)
  rcases t with ho|good
  · have hdet : g.val.val.det = 1 := congrArg Units.val (hd g)
    have odd : Odd (l.count 1) := Nat.odd_iff.mpr ho
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, he.neg_one_pow, hg,
      coeff_zero_eq_eval_zero, cyclo_sign, odd.neg_one_pow] at hdet
    norm_num at hdet
  · exact good

-- Adapted from nixhound, reduction oeis-a085495.R2, from SL to GL.
lemma plane_involution (H : Subgroup (GL (Fin 2) ℚ)) [Finite H]
    (hd : ∀ x : H, GeneralLinearGroup.det x.val = 1) :
    ∃ r : GL (Fin 2) ℚ, r*r=1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x : H, ∃ y : H, r * x.val = y.val * r := by
  classical
  let _ := Fintype.ofFinite H
  let mat (x : H) : Matrix (Fin 2) (Fin 2) ℚ := x.val.val
  have mat_mul (x y : H) : mat (x*y)=mat x * mat y := rfl
  have mat_one : mat 1=1 := rfl
  have mat_inv (x : H) : mat x⁻¹ = (mat x).adjugate := by
    have h : (mat x).det = 1 := congrArg Units.val (hd x)
    have hi : mat x⁻¹ * mat x = 1 := by rw [← mat_mul,inv_mul_cancel,mat_one]
    have ha : mat x * (mat x).adjugate = 1 := by rw [Matrix.mul_adjugate,h,one_smul]
    exact left_inv_eq_right_inv hi ha
  let gram := ∑ x : H, (mat x).transpose * mat x
  have invariant (h : H) : (mat h).transpose * gram * mat h = gram := by
    dsimp only [gram]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => by
      simp [mat_mul,Matrix.transpose_mul,mul_assoc])
  have sym : gram 1 0 = gram 0 1 := by
    have e : gram.transpose = gram := by simp [gram,Matrix.transpose_sum,Matrix.transpose_mul]
    exact congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 1) e
  have pos : 0 < gram 0 0 := by
    simp only [gram,Matrix.sum_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
    apply Finset.sum_pos'
    · intro x _
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    · refine ⟨1,Finset.mem_univ _, ?_⟩
      norm_num [mat_one, Matrix.one_apply]
  let z := 2*gram 0 1/gram 0 0
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1,z;0,-1]
  have square : R*R=1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R,Matrix.mul_apply,Fin.sum_univ_two]
  let r : GL (Fin 2) ℚ := ⟨R,R,square,square⟩
  have rr : r*r=1 := Units.ext square
  refine ⟨r,rr, ?_, ?_⟩
  · apply Units.ext
    change R.det = -1
    norm_num [R,Matrix.det_fin_two]
  · intro h
    refine ⟨h⁻¹, ?_⟩
    apply mul_right_cancel (b := r)
    rw [mul_assoc ((h⁻¹).val),rr,mul_one]
    have cancel : mat h * mat h⁻¹ = 1 := by rw [←mat_mul,mul_inv_cancel,mat_one]
    have comm : (mat h).transpose * gram = gram * mat h⁻¹ := by
      have e := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m * mat h⁻¹) (invariant h)
      simpa only [mul_assoc,cancel,mul_one] using e
    have eq := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ => m 0 0) comm
    simp [mat_inv,Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,sym] at eq
    have entry : mat h 1 1 = mat h 0 0 + z*mat h 1 0 := by
      dsimp [z]
      field_simp [pos.ne']
      linarith
    apply Units.ext
    change R * mat h * R = mat h⁻¹
    rw [mat_inv,Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,entry] <;> ring

/- Projections of GAP IMF Z-classes, in database order. Each row gives the
group order and the cyclotomic indices of one element, with multiplicity.
The four hypotheses are coverage assertions. There is no SL assumption.
The two group variables range over the finite family above. The
averages test maximality up to rational conjugacy, using finite sums. -/

def H1 : Prop := ∀ G : Subgroup (GL (Fin 4) ℚ), ∀ [Fintype G],
  (∀ g : G, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 4^4 ∧
    ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
  (∀ K : Subgroup (GL (Fin 4) ℚ),
    (∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 4^4 ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
    Nat.card G < Nat.card K → ∀ (φ : G →* K) (i j : Fin 4),
      ∑ g : G, (φ g).val.val * Matrix.single i j 1 * g.val.inv = 0) →
  (∀ W : Submodule ℚ (Fin 4 → ℚ),
    (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
  ∃ l : List ℕ, (Nat.card G,l) ∈ [
    (384,[1,1,1,2]), (1152,[1,2,6]), (288,[1,1,1,2]),
    (144,[1,1,1,2]), (240,[1,1,1,2]), (240,[1,1,1,2])] ∧
    ∃ g : G, g.val.val.charpoly = (l.map fun m => cyclotomic m ℚ).prod

def H2 : Prop := ∀ G : Subgroup (GL (Fin 6) ℚ), ∀ [Fintype G],
  (∀ g : G, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 6^6 ∧
    ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
  (∀ K : Subgroup (GL (Fin 6) ℚ),
    (∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 6^6 ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
    Nat.card G < Nat.card K → ∀ (φ : G →* K) (i j : Fin 6),
      ∑ g : G, (φ g).val.val * Matrix.single i j 1 * g.val.inv = 0) →
  (∀ W : Submodule ℚ (Fin 6 → ℚ),
    (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
  ∃ l : List ℕ, (Nat.card G,l) ∈ [
    (46080,[1,1,1,1,1,2]), (46080,[1,1,1,1,1,2]), (46080,[1,1,1,1,1,2]),
    (4608,[1,1,1,1,1,2]), (4608,[1,1,1,1,1,2]), (23040,[1,1,1,2,4]),
    (10368,[1,1,1,1,1,2]), (103680,[1,2,3,6]), (103680,[1,2,3,6]),
    (288,[1,2,3,6]), (288,[1,2,3,6]), (10080,[1,1,1,1,1,2]),
    (10080,[1,1,1,1,1,2]), (672,[1,2,3,6]), (240,[1,1,1,2,2,2]),
    (240,[1,1,1,2,2,2]), (240,[1,1,1,2,2,2])] ∧
    ∃ g : G, g.val.val.charpoly = (l.map fun m => cyclotomic m ℚ).prod

def H3 : Prop := ∀ G : Subgroup (GL (Fin 8) ℚ), ∀ [Fintype G],
  (∀ g : G, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 8^8 ∧
    ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
  (∀ K : Subgroup (GL (Fin 8) ℚ),
    (∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 8^8 ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
    Nat.card G < Nat.card K → ∀ (φ : G →* K) (i j : Fin 8),
      ∑ g : G, (φ g).val.val * Matrix.single i j 1 * g.val.inv = 0) →
  (∀ W : Submodule ℚ (Fin 8 → ℚ),
    (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
  ∃ l : List ℕ, (Nat.card G,l) ∈ [
    (10321920,[1,1,1,1,1,1,1,2]), (10321920,[1,1,1,1,1,1,1,2]), (10321920,[1,1,1,1,1,1,1,2]),
    (2654208,[1,1,1,1,1,2,6]), (696729600,[1,2,4,8]), (6912,[3,3,6,6]),
    (497664,[1,1,1,2,3,3]), (62208,[1,1,1,2,3,3]), (62208,[1,1,1,2,3,3]),
    (41472,[1,1,1,1,1,1,1,2]), (725760,[1,1,1,1,1,1,1,2]), (725760,[1,1,1,1,1,1,1,2]),
    (2592,[6,6,6,6]), (115200,[1,1,1,1,1,1,1,2]), (115200,[1,1,1,1,1,1,1,2]),
    (28800,[1,1,1,1,2,2,2,2]), (57600,[1,1,1,1,1,1,1,2]), (1440,[30]),
    (1440,[30]), (1152,[2,2,3,6,6]), (1152,[2,2,3,6,6]),
    (3456,[1,1,2,2,6,6]), (672,[1,2,4,8]), (672,[1,1,1,1,1,2,2,2]),
    (672,[1,1,1,1,1,2,2,2]), (672,[1,1,1,1,1,2,2,2])] ∧
    ∃ g : G, g.val.val.charpoly = (l.map fun m => cyclotomic m ℚ).prod

def H4 : Prop := ∀ G : Subgroup (GL (Fin 10) ℚ), ∀ [Fintype G],
  (∀ g : G, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 10^10 ∧
    ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
  (∀ K : Subgroup (GL (Fin 10) ℚ),
    (∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ 10^10 ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) →
    Nat.card G < Nat.card K → ∀ (φ : G →* K) (i j : Fin 10),
      ∑ g : G, (φ g).val.val * Matrix.single i j 1 * g.val.inv = 0) →
  (∀ W : Submodule ℚ (Fin 10 → ℚ),
    (∀ g : G, W.map g.val.val.mulVecLin ≤ W) → W = ⊥ ∨ W = ⊤) →
  ∃ l : List ℕ, (Nat.card G,l) ∈ [
    (3715891200,[1,2,5,10]), (3715891200,[1,2,2,2,2,2,2,2,3]), (3715891200,[1,2,5,10]),
    (1857945600,[1,2,2,2,3,4,6]), (737280,[1,2,5,10]), (29491200,[1,2,16]),
    (29491200,[1,2,5,10]), (122880,[1,2,5,10]), (122880,[1,2,2,2,3,6,6]),
    (7680,[1,1,1,2,2,2,4,4]), (7680,[1,1,1,2,2,2,4,4]), (23040,[1,2,4,4,8]),
    (23040,[1,1,1,2,3,3,6]), (4147200,[1,2,3,3,6,6]), (4147200,[1,2,3,6,12]),
    (4147200,[1,2,4,4,8]), (4147200,[1,2,3,6,12]), (4147200,[1,2,5,10]),
    (4147200,[1,1,1,2,2,2,4,4]), (2073600,[1,2,4,4,8]), (2073600,[1,2,4,4,8]),
    (2073600,[1,2,5,10]), (480,[1,2,5,10]), (480,[1,2,5,10]),
    (29859840,[1,2,5,10]), (1866240,[1,2,5,10]), (1866240,[1,2,3,6,6,6]),
    (38880,[1,1,1,2,2,2,3,6]), (23040,[1,1,1,2,2,2,4,4]), (23040,[1,2,3,4,4,6]),
    (103680,[1,2,5,10]), (311040,[1,1,1,2,2,2,4,4]), (311040,[1,2,8,8]),
    (8640,[1,2,3,3,6,6]), (8640,[1,2,3,3,6,6]), (8640,[1,1,1,1,1,2,2,2,2,2]),
    (8640,[1,2,5,10]), (1440,[1,1,2,2,3,6,6]), (1440,[1,1,2,2,3,6,6]),
    (1440,[1,1,2,2,3,6,6]), (1440,[1,1,2,2,4,4,4]), (79833600,[1,2,5,10]),
    (79833600,[1,1,1,1,1,2,2,2,2,2]), (2640,[1,1,1,1,1,2,2,2,2,2]), (2640,[1,2,5,10]),
    (2640,[1,2,5,10])] ∧
    ∃ g : G, g.val.val.charpoly = (l.map fun m => cyclotomic m ℚ).prod

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085495_R3.H1 := by
  intro c4 c6 c8 c10 n hn hu G finite hd hm hi
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨H,order,detH,gridH,maxH,irrH⟩ := bounded_model hn G hd hm hi
    rw [order]
    have fin : Finite H :=
      (finite_grid n).subset (show (H : Set (GL (Fin n) ℚ)) ⊆ _ from fun g hg => gridH ⟨g,hg⟩)
    let _ := Fintype.ofFinite H
    have test (K : Subgroup (GL (Fin n) ℚ))
        (bound : ∀ g : K, ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ n^n ∧
          ∀ i, ∃ z : ℤ, |z| ≤ (q : ℤ) ∧ (q : ℚ)*g.val.val i j = (z : ℚ)) :
        Nat.card H < Nat.card K → ∀ (φ : H →* K) (i j : Fin n),
          ∑ g : H, (φ g).val.val * Matrix.single i j 1 * g.val.inv = 0 := by
      have fk : Finite K :=
        (finite_grid n).subset (show (K : Set (GL (Fin n) ℚ)) ⊆ _ from fun g hg => bound ⟨g,hg⟩)
      exact (average_test H K irrH).mp (maxH K bound)
    have cases : n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by
      rw [Nat.even_iff] at he
      omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · obtain ⟨r,s,t,u⟩ := plane_involution G hd
      exact (excluded G hd hm r s t u).elim
    · apply audit detH he (c4 H gridH test irrH)
      decide
    · apply audit detH he (c6 H gridH test irrH)
      decide
    · apply audit detH he (c8 H gridH test irrH)
      decide
    · apply audit detH he (c10 H gridH test irrH)
      decide
  · let r := Units.map (Int.castRingHom (Matrix (Fin n) (Fin n) ℚ)).toMonoidHom (-1)
    exfalso
    apply excluded G hd hm r
    · simp [r]
    · ext
      simp [r,Matrix.det_neg,ho.neg_one_pow]
    · exact fun h => ⟨h, by simp [r]⟩

end OMA.R_oeis_a085495_R3_H1_R1
