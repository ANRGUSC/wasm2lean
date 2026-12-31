__attribute__((used)) static const unsigned char t[10]={0,0,0,1,2,3,5,7,9,11};
__attribute__((export_name("cc2lean_K"))) unsigned K(unsigned x){return x<10?t[x]:x&7;}
