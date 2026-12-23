module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk160 : stripCertificateChunkCheck30 2 stripCertificate2 40960 = true := by
  decide +kernel

theorem stripCertificate2_chunk161 : stripCertificateChunkCheck30 2 stripCertificate2 41216 = true := by
  decide +kernel

theorem stripCertificate2_chunk162 : stripCertificateChunkCheck30 2 stripCertificate2 41472 = true := by
  decide +kernel

theorem stripCertificate2_chunk163 : stripCertificateChunkCheck30 2 stripCertificate2 41728 = true := by
  decide +kernel

theorem stripCertificate2_chunk164 : stripCertificateChunkCheck30 2 stripCertificate2 41984 = true := by
  decide +kernel

theorem stripCertificate2_chunk165 : stripCertificateChunkCheck30 2 stripCertificate2 42240 = true := by
  decide +kernel

theorem stripCertificate2_chunk166 : stripCertificateChunkCheck30 2 stripCertificate2 42496 = true := by
  decide +kernel

theorem stripCertificate2_chunk167 : stripCertificateChunkCheck30 2 stripCertificate2 42752 = true := by
  decide +kernel

end HalvingLines
